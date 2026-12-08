import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Prod

/-- An evolution algebra admits a basis with zero products between distinct basis vectors. -/
def KMVQuestion12.IsEvolutionAlgebra {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  (∀ x y, μ x y = μ y x) ∧
    ∃ (ι : Type) (b : Module.Basis ι K V), ∀ i j, i ≠ j → μ (b i) (b j) = 0

/-- Restrict the given multiplication to a multiplication-closed subspace. -/
noncomputable def KMVQuestion12.inheritedProduct {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] (μ : V →ₗ[K] V →ₗ[K] V)
    (S : Submodule K V) (closed : ∀ (x y : V), x ∈ S → y ∈ S → μ x y ∈ S) :
    S →ₗ[K] S →ₗ[K] S :=
  (μ.domRestrict₁₂ S S).codRestrict₂ S.subtype Subtype.val_injective
    (fun x y => ⟨⟨μ x.val y.val, closed x.val y.val x.property y.property⟩, rfl⟩)

/-- Heredity requires an intrinsic natural basis in every subalgebra. -/
def KMVQuestion12.Hereditary {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  ∀ (S : Submodule K V) (closed : ∀ (x y : V), x ∈ S → y ∈ S → μ x y ∈ S),
    KMVQuestion12.IsEvolutionAlgebra (KMVQuestion12.inheritedProduct μ S closed)

/-- A two-factor direct sum multiplies componentwise. -/
def KMVQuestion12.directSumProduct {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (μ : V →ₗ[K] V →ₗ[K] V) (ν : W →ₗ[K] W →ₗ[K] W) :
    (V × W) →ₗ[K] (V × W) →ₗ[K] (V × W) :=
  (LinearMap.prodMapLinear K V W V W (S := K)).comp (μ.prodMap ν)

/-- The affirmative direct-sum assertion of arXiv:2610.22248v1, Question 12. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] (m n : ℕ)
    (μ : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (ν : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)),
    KMVQuestion12.IsEvolutionAlgebra μ → KMVQuestion12.IsEvolutionAlgebra ν →
      KMVQuestion12.Hereditary μ → KMVQuestion12.Hereditary ν →
        KMVQuestion12.Hereditary (KMVQuestion12.directSumProduct μ ν)
