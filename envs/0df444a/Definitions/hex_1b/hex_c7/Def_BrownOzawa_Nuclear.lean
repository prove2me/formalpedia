-- Prove2me | Definitions.hex_1b.hex_c7.Def_BrownOzawa_Nuclear
-- name    : BrownOzawa_Nuclear
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:53:30.028872+00:00
-- url     : https://prove2.me/theorems/1bc7ef69-5ffc-5442-bbf4-afc55314fb67
-- title:
--   Nuclear maps and nuclear C$^*$-algebras (completely positive approximation property)
-- statement:
--   Let $A,B$ be C$^*$-algebras.
--
--   1. `cpComp ψ φ` is the composition of completely positive maps, and `cpId A` is the identity of $A$ as a completely positive map.
--   2. `IsNuclearMap θ` says that a map $\theta\colon A\to B$ is *nuclear*: for every finite set $F\subseteq A$ and every $\varepsilon>0$ there are $k\in\mathbb N$ and completely positive contractions $\varphi\colon A\to M_k(\mathbb C)$ and $\psi\colon M_k(\mathbb C)\to B$ with
--   $$\|\psi(\varphi(a))-\theta(a)\|<\varepsilon\qquad(a\in F).$$
--   This is the point-norm convergence of a net $\psi_\lambda\circ\varphi_\lambda\to\theta$ of such factorizations.
--   3. `IsNuclear A` says that $A$ is *nuclear*: the identity map of $A$ is nuclear (the completely positive approximation property).
--   4. For a compact Hausdorff space $X$: `diagHom x` is the $*$-homomorphism $C(X)\to M_k(\mathbb C)$, $f\mapsto\mathrm{diag}(f(x_1),\dots,f(x_k))$, `diagCP x` is the same map as a completely positive map, `ofRealCM g` and `sqrtCM g` are $g$ and $\sqrt g$ as complex-valued functions, and `sumDiag ρ` is the map $M_k(\mathbb C)\to C(X)$, $T\mapsto\sum_j T_{jj}\,\rho_j$.
--
--   **Formalization Note** Contractive means $\|\varphi(a)\|\le\|a\|$ for all $a$. Matrix algebras are Mathlib's `CStarMatrix (Fin k) (Fin k) ℂ`.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Chapter 2, nuclear maps and the completely positive approximation property. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_e5.hex_c1.Def_BrownOzawa_Choi
import Mathlib

/-!
# Nuclear maps and nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

A map `θ : A → B` between C⋆-algebras is *nuclear* if it is a point-norm limit of maps that
factor as `ψ ∘ φ` through a matrix algebra, with `φ : A → Mₖ(ℂ)` and `ψ : Mₖ(ℂ) → B` completely
positive contractions. `A` is *nuclear* if `id_A` is nuclear (the completely positive
approximation property). Point-norm convergence of a net is phrased here with finite sets: for
every finite `F ⊆ A` and `ε > 0` there is a factorization with `‖ψ(φ(a)) - θ(a)‖ < ε` on `F`.

* `IsNuclearMap.comp_left`, `IsNuclearMap.comp_right`: composing a nuclear map with a completely
  positive contraction on either side gives a nuclear map;
* `IsNuclearMap.of_approx`: nuclear maps are closed under point-norm limits;
* `isNuclear_matrix`: matrix algebras are nuclear;
* `isNuclear_continuousMap`: `C(X)` is nuclear for every compact Hausdorff space `X`
  (commutative C⋆-algebras are nuclear, Brown–Ozawa Proposition 2.4.2, unital case).

The proof of the last one is the classical one. Given `f₁, …, fₙ ∈ C(X)` and `ε > 0`, cover `X` by
finitely many open sets `Uⱼ ∋ xⱼ` on which every `fᵢ` varies by less than `ε/2` and take a
partition of unity `(ρⱼ)` subordinate to it. Then `φ(f) = diag(f(x₁), …, f(xₖ))` is a
⋆-homomorphism, `ψ(T) = ∑ⱼ Tⱼⱼ ρⱼ` is completely positive because its Choi matrix `diag(ρⱼ)` is
positive, and `ψ(φ(f)) = ∑ⱼ f(xⱼ) ρⱼ` is within `ε/2` of `f`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

namespace BrownOzawa

section

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- The composition of completely positive maps. -/
def cpComp (ψ : B →CP C) (φ : A →CP B) : A →CP C where
  toLinearMap := ψ.toLinearMap ∘ₗ φ.toLinearMap
  map_cstarMatrix_nonneg' _ M hM := ψ.map_cstarMatrix_nonneg _ (φ.map_cstarMatrix_nonneg M hM)



/-- The identity map is completely positive. -/
def cpId (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    A →CP A where
  toLinearMap := LinearMap.id
  map_cstarMatrix_nonneg' _ _ hM := hM



/-- `θ : A → B` is *nuclear*: for every finite set `F ⊆ A` and `ε > 0` there are completely
positive contractions `φ : A → Mₖ(ℂ)` and `ψ : Mₖ(ℂ) → B` with `‖ψ(φ(a)) - θ(a)‖ < ε` for
`a ∈ F`. -/
def IsNuclearMap (θ : A → B) : Prop :=
  ∀ (F : Finset A) (ε : ℝ), 0 < ε → ∃ (k : ℕ) (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ)
    (ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP B), (∀ a, ‖φ a‖ ≤ ‖a‖) ∧ (∀ x, ‖ψ x‖ ≤ ‖x‖) ∧
      ∀ a ∈ F, ‖ψ (φ a) - θ a‖ < ε

variable (A) in
/-- A C⋆-algebra is *nuclear* if its identity map is nuclear (the completely positive
approximation property). -/
def IsNuclear : Prop := IsNuclearMap (id : A → A)









end

/-! ### Commutative C⋆-algebras are nuclear -/

section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- `f ↦ diag(f(x₁), …, f(xₖ))`, a ⋆-homomorphism `C(X) → Mₖ(ℂ)`. -/
def diagHom {k : ℕ} (x : Fin k → X) : C(X, ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ where
  toFun f := CStarMatrix.ofMatrix (Matrix.diagonal fun j => f (x j))
  map_one' := by
    change Matrix.diagonal (fun j => (1 : C(X, ℂ)) (x j)) = (1 : Matrix (Fin k) (Fin k) ℂ)
    simp [Matrix.diagonal_one]
  map_mul' f g := by
    change Matrix.diagonal (fun j => (f * g) (x j)) =
      Matrix.diagonal (fun j => f (x j)) * Matrix.diagonal (fun j => g (x j))
    rw [Matrix.diagonal_mul_diagonal]
    rfl
  map_zero' := by
    change Matrix.diagonal (fun j => (0 : C(X, ℂ)) (x j)) = (0 : Matrix (Fin k) (Fin k) ℂ)
    simp
  map_add' f g := by
    change Matrix.diagonal (fun j => (f + g) (x j)) =
      Matrix.diagonal (fun j => f (x j)) + Matrix.diagonal (fun j => g (x j))
    rw [Matrix.diagonal_add]
    rfl
  commutes' r := by
    change Matrix.diagonal (fun j => (algebraMap ℂ C(X, ℂ) r) (x j)) =
      (algebraMap ℂ (Matrix (Fin k) (Fin k) ℂ) r)
    rw [Matrix.algebraMap_eq_diagonal]
    rfl
  map_star' f := by
    change Matrix.diagonal (fun j => (star f) (x j)) =
      (Matrix.diagonal fun j => f (x j)).conjTranspose
    rw [Matrix.diagonal_conjTranspose]
    rfl



/-- `diagHom` as a completely positive map. -/
def diagCP {k : ℕ} (x : Fin k → X) : C(X, ℂ) →CP CStarMatrix (Fin k) (Fin k) ℂ where
  toLinearMap := (diagHom x).toLinearMap
  map_cstarMatrix_nonneg' n M hM :=
    CompletelyPositiveMapClass.map_cstarMatrix_nonneg' (diagHom x) n M hM

/-- The complex-valued version of a real continuous function. -/
def ofRealCM (g : C(X, ℝ)) : C(X, ℂ) := ⟨fun y => (g y : ℂ), by fun_prop⟩

/-- The square root of a nonnegative real continuous function, as a complex function. -/
def sqrtCM (g : C(X, ℝ)) : C(X, ℂ) := ⟨fun y => (Real.sqrt (g y) : ℂ), by fun_prop⟩



/-- `T ↦ ∑ⱼ Tⱼⱼ ρⱼ`. -/
def sumDiag {k : ℕ} (ρ : Fin k → C(X, ℝ)) : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] C(X, ℂ) where
  toFun T := ∑ j, T j j • ofRealCM (ρ j)
  map_add' S T := by
    simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c T := by
    simp only [CStarMatrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]











end

end BrownOzawa


