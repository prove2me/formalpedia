-- Prove2me | Definitions.hex_6c.hex_3c.Def_CVQKD_Discrete_Protocol_Stability
-- name    : CVQKD_Discrete_Protocol_Stability
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:08:53.027893+00:00
-- url     : https://prove2.me/theorems/6c3caaaf-eab8-51e5-8927-ea093b376658
-- title:
--   CVQKD definitions for Discrete / Protocol / Stability
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Stability` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Regularised joint filter. A variational order proof in arbitrary Hilbert spaces, without diagonalising either marginal. Specifically, it provides `difference_drift`, `regularized_distance` (2 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Stability` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Stability.lean#L19-L85

import Definitions.hex_a4.hex_98.Def_CVQKD_Discrete_Protocol_Regularized
import Definitions.hex_52.hex_97.Def_CVQKD_Discrete_Protocol_Sylvester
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
variable [CompleteSpace H] [CompleteSpace G]
open scoped NNReal

theorem difference_drift {S : H →L[ℂ] H} (hS : S.IsPositive)
    (A : G →L[ℂ] H) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (he : ε ≤ δ) (x : H) :
    let B := regularizedAdjoint hS A hδ - regularizedAdjoint hS A hε
    (inner ℂ (B x) (B (S x))).re ≤
      δ * (inner ℂ x (S x)).re - (δ/2) * ‖B x‖^2 := by
  let V := regularizedAdjoint hS A hδ
  let W := regularizedAdjoint hS A hε
  let B := V - W
  have hv : V (S x) = _ := regularized_equation hS A hδ x
  have hw : W (S x) = _ := regularized_equation hS A hε x
  have hb : B (S x) = -(adjoint A (A (B x))) - (δ:ℂ) • B x -
      ((δ-ε:ℝ):ℂ) • W x := by
    change V (S x) - W (S x) = _
    rw [hv,hw]
    simp only [B,V,W, sub_apply, map_sub, Complex.ofReal_sub]
    module
  have hi : (inner ℂ (B x) (B (S x))).re =
      -‖A (B x)‖^2 - δ * ‖B x‖^2 - (δ-ε) * (inner ℂ (B x) (W x)).re := by
    rw [hb]
    simp only [inner_sub_right,inner_neg_right,adjoint_inner_right,inner_smul_right,
      Complex.sub_re,Complex.neg_re,Complex.re_ofReal_mul]
    rw [show (inner ℂ (A (B x)) (A (B x))).re = _ from
        (norm_sq_eq_re_inner (𝕜 := ℂ) (A (B x))).symm,
      show (inner ℂ (B x) (B x)).re = _ from (norm_sq_eq_re_inner (𝕜 := ℂ) (B x)).symm]
  have hw' : 4 * ‖W x‖^2 ≤ (inner ℂ x (S x)).re :=
    (filter_quarter_form S hS A W hε (regularized_equation hS A hε) x).trans_eq
      (inner_re_symm (𝕜 := ℂ) _ _)
  have hc : -(inner ℂ (B x) (W x)).re ≤ (‖B x‖^2+‖W x‖^2)/2 := by
    have := sq_nonneg ‖B x + W x‖
    rw [norm_add_sq (𝕜 := ℂ)] at this
    change 0 ≤ ‖B x‖^2 + 2*(inner ℂ (B x) (W x)).re + ‖W x‖^2 at this
    linarith
  have ht := (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr he)).trans
    (mul_le_mul_of_nonneg_right (show δ-ε ≤ δ by linarith) (by positivity))
  change (inner ℂ (B x) (B (S x))).re ≤ δ * _ - δ/2 * ‖B x‖^2
  rw [hi]
  nlinarith only [ht,mul_le_mul_of_nonneg_left hw' hδ.le,
    mul_nonneg hδ.le (sq_nonneg ‖W x‖),sq_nonneg ‖A (B x)‖]

theorem regularized_distance {S : H →L[ℂ] H} (hS : S.IsPositive)
    (A : G →L[ℂ] H) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (he : ε ≤ δ) :
    ‖regularizedAdjoint hS A hδ - regularizedAdjoint hS A hε‖ ≤ Real.sqrt δ := by
  let B := regularizedAdjoint hS A hδ - regularizedAdjoint hS A hε
  let f := fun x => ‖B x‖^2 - δ * ‖x‖^2
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hδ.le]
  apply sub_nonpos.mp
  apply variational_nonpositive S hS f (by positivity : 0 < δ/2)
    (sq_nonneg ‖B‖) (by positivity : 0 ≤ δ*‖S‖^2) _ _ x
  · intro z
    unfold f
    rw [← mul_pow]
    exact (sub_le_self _ (by positivity)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm z) 2)
  intro z t ht
  have h := difference_drift hS A hδ hε he z
  change (inner ℂ (B z) (B (S z))).re ≤ _ - δ/2 * ‖B z‖^2 at h
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (S.le_opNorm z) 2) (by positivity : 0 ≤ t^2*δ)
  simp only [f,map_sub,map_smul,norm_sub_sq (𝕜 := ℂ),inner_smul_right,
    RCLike.re_to_complex, Complex.re_ofReal_mul, norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ht]
  nlinarith only [hu,mul_le_mul_of_nonneg_left h ht.le,
    mul_nonneg (sq_nonneg t) (sq_nonneg ‖B (S z)‖),
    mul_nonneg ht.le (mul_nonneg (sq_nonneg δ) (sq_nonneg ‖z‖))]

end CVQKD.Discrete


