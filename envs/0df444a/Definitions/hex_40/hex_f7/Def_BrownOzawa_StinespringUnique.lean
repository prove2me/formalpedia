-- Prove2me | Definitions.hex_40.hex_f7.Def_BrownOzawa_StinespringUnique
-- name    : BrownOzawa_StinespringUnique
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:52:58.877484+00:00
-- url     : https://prove2.me/theorems/40f7bcc4-945c-5eaf-961d-66479042968b
-- title:
--   Gram-matrix maps for comparing two Stinespring dilations
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $H,K_1,K_2$ complex Hilbert spaces, $\pi_i\colon A\to\mathbb B(K_i)$ unital $*$-representations and $V_i\colon H\to K_i$ bounded operators. This bundle provides the maps used to show that minimal Stinespring dilations are unitarily equivalent.
--
--   1. `T π V` is the linear map from the free vector space on $A\times H$ to $K$, $\sum c_{a,\xi}\,(a,\xi)\mapsto\sum c_{a,\xi}\,\pi(a)V\xi$. Its range is the span of $\pi(A)VH$.
--   2. `lmul a` is left multiplication $(b,\xi)\mapsto(ab,\xi)$ on that free vector space, so that $T(a\cdot x)=\pi(a)T(x)$.
--   3. `isoExt π V π₂ V₂ h h₁` is, when $V_1^*\pi_1(a)V_1=V_2^*\pi_2(a)V_2$ for all $a$ (hypothesis `h`) and $\pi_1(A)V_1H$ spans a dense subspace (`h₁`), the linear isometry $K_1\to K_2$ extending $T_1x\mapsto T_2x$.
--   4. `unitary π V π₂ V₂ h h₁ h₂` is that isometry as a unitary $K_1\to K_2$ when also $\pi_2(A)V_2H$ spans a dense subspace.
--
--   The bundle proves along the way that the two families $\pi_i(a)V_i\xi$ have the same Gram matrix $\langle\xi,V_i^*\pi_i(a^*b)V_i\eta\rangle$, so $\|T_1x\|=\|T_2x\|$.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Remarks 1.5.5, p. 11. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Mathlib

/-!
# Uniqueness of minimal Stinespring dilations (Brown–Ozawa, after Theorem 1.5.3)

Let `φ : A → 𝔹(H)` be completely positive, and let `(π₁, K₁, V₁)` and `(π₂, K₂, V₂)` be two
Stinespring dilations of `φ`, i.e. `φ(a) = V₁⋆ π₁(a) V₁ = V₂⋆ π₂(a) V₂`, which are *minimal*:
`π_i(A) V_i H` spans a dense subspace of `K_i`. Then there is a unitary `U : K₁ → K₂` with
`U V₁ = V₂` and `U π₁(a) = π₂(a) U`.

Only the equality `V₁⋆ π₁(a) V₁ = V₂⋆ π₂(a) V₂` is used, so `φ` does not appear in the statement.

The proof is the usual one. Both families `π_i(a) V_i ξ` have the same Gram matrix
`⟪π_i(a) V_i ξ, π_i(b) V_i η⟫ = ⟪ξ, V_i⋆ π_i(a⋆b) V_i η⟫`, so `π₁(a) V₁ ξ ↦ π₂(a) V₂ ξ` extends
to a linear isometry from the span, which is dense, and hence to all of `K₁`. Its range is closed
and contains a dense set, so it is onto.
-/

open scoped InnerProductSpace
open ContinuousLinearMap

noncomputable section

namespace BrownOzawa

namespace StinespringUnique

universe u v w₁ w₂

variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w₁} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The linear map `Σ c_{a,ξ} δ_{(a,ξ)} ↦ Σ c_{a,ξ} π(a) V ξ`. -/
def T (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : ((A × H) →₀ ℂ) →ₗ[ℂ] K :=
  Finsupp.linearCombination ℂ fun p : A × H => π p.1 (V p.2)

variable (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)

omit [CompleteSpace H] in
lemma T_single (p : A × H) (c : ℂ) : T π V (Finsupp.single p c) = c • π p.1 (V p.2) := by
  simp [T]

omit [CompleteSpace H] in
lemma range_T : LinearMap.range (T π V) =
    Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) :=
  Finsupp.range_linearCombination ℂ

omit [CompleteSpace H] in
lemma denseRange_T (h : Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) :
    Set K)) : DenseRange (T π V) := by
  rw [DenseRange, ← LinearMap.coe_range, range_T]
  exact h

/-- The Gram matrix of the family `π(a) V ξ`. -/
lemma inner_rep_V (a b : A) (ξ η : H) :
    ⟪π a (V ξ), π b (V η)⟫_ℂ = ⟪ξ, (adjoint V ∘L π (star a * b) ∘L V) η⟫_ℂ := by
  rw [comp_apply, comp_apply, adjoint_inner_right, map_mul, ContinuousLinearMap.mul_def, comp_apply, map_star,
    star_eq_adjoint, adjoint_inner_right]

/-- **Extension of the multiplication**: `T(a ⋅ x) = π(a) T(x)`. -/
def lmul (a : A) : ((A × H) →₀ ℂ) →ₗ[ℂ] ((A × H) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ fun p : A × H => (a * p.1, p.2)





variable {K₂ : Type w₂} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
variable {π V} {π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)} {V₂ : H →L[ℂ] K₂}

lemma inner_T_eq (h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂)
    (x y : (A × H) →₀ ℂ) : ⟪T π₂ V₂ x, T π₂ V₂ y⟫_ℂ = ⟪T π V x, T π V y⟫_ℂ := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, inner_add_left, hx, hx']
  | single p c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, inner_add_right, hy, hy']
    | single q d =>
      simp only [T_single, inner_smul_left, inner_smul_right, inner_rep_V, h]

lemma norm_T_eq (h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂)
    (x : (A × H) →₀ ℂ) : ‖T π₂ V₂ x‖ = ‖T π V x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sq_eq_re_inner ℂ,
    @norm_sq_eq_re_inner ℂ, inner_T_eq h]

variable (π V π₂ V₂) in
/-- The isometry `K₁ → K₂` extending `T₁ x ↦ T₂ x`. (Later Mathlib has this as
`LinearMap.extendOfIsometry`.) -/
def isoExt (h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂)
    (h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K)) :
    K →ₗᵢ[ℂ] K₂ where
  toLinearMap := ((T π₂ V₂).extendOfNorm (T π V) : K →ₗ[ℂ] K₂)
  norm_map' x := (denseRange_T π V h₁).induction_on
    (p := fun x => ‖(T π₂ V₂).extendOfNorm (T π V) x‖ = ‖x‖) x
    (isClosed_eq (by fun_prop) continuous_norm) fun y => by
      rw [LinearMap.extendOfNorm_eq (denseRange_T π V h₁)
        ⟨1, fun z => by rw [norm_T_eq h, one_mul]⟩, norm_T_eq h]

lemma isoExt_T (h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂)
    (h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K))
    (x : (A × H) →₀ ℂ) : isoExt π V π₂ V₂ h h₁ (T π V x) = T π₂ V₂ x :=
  LinearMap.extendOfNorm_eq (denseRange_T π V h₁) ⟨1, fun z => by rw [norm_T_eq h, one_mul]⟩ x

variable (π V π₂ V₂) in
/-- The unitary `U : K₁ → K₂` with `U (π₁(a) V₁ ξ) = π₂(a) V₂ ξ`. -/
def unitary (h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂)
    (h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K))
    (h₂ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₂ p.1 (V₂ p.2)) : Set K₂)) :
    K ≃ₗᵢ[ℂ] K₂ :=
  LinearIsometryEquiv.ofSurjective
    (isoExt π V π₂ V₂ h h₁) <| by
    set U := isoExt π V π₂ V₂ h h₁
    have hcl : IsClosed (Set.range U) := U.isometry.isClosedEmbedding.isClosed_range
    have hsub : Set.range (T π₂ V₂) ⊆ Set.range U := by
      rintro _ ⟨x, rfl⟩
      exact ⟨T π V x, isoExt_T h h₁ x⟩
    rw [← Set.range_eq_univ, ← hcl.closure_eq, ← Set.univ_subset_iff,
      ← (denseRange_T π₂ V₂ h₂).closure_eq]
    exact closure_mono hsub

variable {h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂}
  {h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K)}
  {h₂ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₂ p.1 (V₂ p.2)) : Set K₂)}







end StinespringUnique



end BrownOzawa


