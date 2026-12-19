-- Prove2me | Definitions.hex_52.hex_97.Def_CVQKD_Discrete_Protocol_Sylvester
-- name    : CVQKD_Discrete_Protocol_Sylvester
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:07:28.862415+00:00
-- url     : https://prove2.me/theorems/5297c03e-bf8c-544a-a45e-f9e2b340e4eb
-- title:
--   CVQKD definitions for Discrete / Protocol / Sylvester
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Sylvester` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Regularised joint filter. A variational order proof in arbitrary Hilbert spaces, without diagonalising either marginal. Specifically, it provides `FilterEquation`, `filterDefect`, `filter_quarter_form`, `filter_remainder`, `filter_square`, `filter_step` (6 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Sylvester` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Sylvester.lean#L15-L80

import Definitions.hex_15.hex_d6.Def_CVQKD_Discrete_Protocol_Variational

/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
namespace CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def filterDefect (S : H →L[ℂ] H) (V : H →L[ℂ] G) (x : H) :=
  4 * ‖V x‖^2 - (inner ℂ (S x) x).re

theorem filter_step (S : H →L[ℂ] H) (hS : S.IsPositive) (V : H →L[ℂ] G)
    (x : H) (t : ℝ) :
    filterDefect S V (x - (t:ℂ) • S x) =
      filterDefect S V x +
      2*t*(‖S x‖^2 - 4*(inner ℂ (V x) (V (S x))).re) + t^2 * filterDefect S V (S x) := by
  have he : inner ℂ (S (S x)) x = inner ℂ (S x) (S x) := hS.isSymmetric _ _
  unfold filterDefect
  rw [map_sub,map_smul,norm_sub_sq (𝕜 := ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,map_sub,map_smul]
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal, he, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex,
    Complex.sub_re,Complex.re_ofReal_mul]
  norm_num [← Complex.ofReal_pow, show (2:ℂ).re = 2 by norm_num, show (2:ℂ).im = 0 by norm_num]
  ring

theorem filter_remainder (S : H →L[ℂ] H) (V : H →L[ℂ] G) (x : H) :
    -(‖S‖^3 * ‖x‖^2) ≤ filterDefect S V (S x) := by
  have h : (inner ℂ (S (S x)) (S x)).re ≤ ‖S‖ * ‖S x‖^2 := by
    refine (re_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm x) 2)
    (norm_nonneg S)
  unfold filterDefect
  nlinarith only [h,he,sq_nonneg ‖V (S x)‖]

variable [CompleteSpace H] [CompleteSpace G]

/-- The adjoint equation for a regularised HS-amplitude filter. S is the
scaled reference. V is the adjoint of the filtered amplitude. -/
def FilterEquation (S : H →L[ℂ] H) (A : G →L[ℂ] H) (V : H →L[ℂ] G) (δ : ℝ) : Prop :=
  ∀ x, V (S x) = adjoint A (S x - A (V x)) - (δ:ℂ) • V x

theorem filter_square (S : H →L[ℂ] H) (A : G →L[ℂ] H) (V : H →L[ℂ] G)
    {δ : ℝ} (he : FilterEquation S A V δ) (x : H) :
    ‖S x‖^2 - 4*(inner ℂ (V x) (V (S x))).re =
      ‖(2:ℂ) • A (V x) - S x‖^2 + 4*δ*‖V x‖^2 := by
  rw [he x,inner_sub_right,adjoint_inner_right,inner_sub_right,inner_smul_right,
    norm_sub_sq (𝕜 := ℂ),norm_smul,inner_smul_left]
  simp only [Complex.norm_ofNat, map_ofNat,inner_self_eq_norm_sq_to_K,RCLike.re_to_complex,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  norm_num [← Complex.ofReal_pow, show (2:ℂ).re = 2 by norm_num, show (2:ℂ).im = 0 by norm_num]
  ring

theorem filter_quarter_form (S : H →L[ℂ] H) (hS : S.IsPositive)
    (A : G →L[ℂ] H) (V : H →L[ℂ] G) {δ : ℝ} (hδ : 0 < δ)
    (he : FilterEquation S A V δ) (x : H) :
    4 * ‖V x‖^2 ≤ (inner ℂ (S x) x).re := by
  apply sub_nonpos.mp
  apply variational_nonpositive S hS (filterDefect S V) hδ
    (by positivity : 0 ≤ 4*‖V‖^2) (by positivity : 0 ≤ ‖S‖^3) _ _ x
  · intro y
    have hp : 0 ≤ (inner ℂ (S y) y).re := hS.re_inner_nonneg_left _
    unfold filterDefect
    nlinarith only [hp,pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm y) 2]
  · intro y t ht
    rw [filter_step S hS,filter_square S A V he]
    have hp : 0 ≤ (inner ℂ (S y) y).re := hS.re_inner_nonneg_left _
    have hl : δ * filterDefect S V y ≤ ‖(2:ℂ) • A (V y) - S y‖^2 + 4*δ*‖V y‖^2 := by
      unfold filterDefect
      nlinarith only [mul_nonneg hδ.le hp,sq_nonneg ‖(2:ℂ) • A (V y) - S y‖]
    nlinarith only [mul_le_mul_of_nonneg_left hl ht.le,
      mul_le_mul_of_nonneg_left (filter_remainder S V y) (sq_nonneg t)]

end CVQKD.Discrete


