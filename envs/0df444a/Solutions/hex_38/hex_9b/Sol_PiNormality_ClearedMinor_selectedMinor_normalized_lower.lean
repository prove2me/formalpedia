-- Prove2me | solution 1 for PiNormality.ClearedMinor.selectedMinor_normalized_lower
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:34:05.507743+00:00
-- url     : https://prove2.me/submissions/21d4e108-d027-4310-8258-24823edcf578

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Theorems.hex_36.hex_4e.Thm_PiNormality_ClearedMinor_selectedMinor_normalized_lower_exact
namespace OAI

namespace PiExponent.Arithmetic

theorem lcmConstant_pos : 0 < lcmConstant := by
  have h : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  dsimp [lcmConstant]
  linarith

end PiExponent.Arithmetic

end OAI


open scoped BigOperators
open OAI.PiExponent
open PiNormality.ClearedRows
open InterpolationMatrix MatrixArithmetic

namespace PiNormality.ClearedMinor

noncomputable section

/-- The looser error used by the aggregate parameter bounds. -/
theorem _root_.PiBaseBProof.PiNormality_ClearedMinor_selectedMinor_normalized_lower {m K : ℕ} {w0 v0 θ F H wmin A η : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (hcount : ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ) ≤
      η * (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ))
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
      -1 + (1 - η) * A - (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i + 1 / wmin) ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ /
        ((Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * H) := by
  have h := selectedMinor_normalized_lower_exact p b hb n q hqn hq hw0 hK hv0 hθ hH
    hF hA hmin hwm hcount selection hdet
  have hconst : TaylorDenominator.logConstant ≤ Arithmetic.lcmConstant := by
    unfold TaylorDenominator.logConstant Arithmetic.lcmConstant
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at *
    linarith
  have hmain := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hF) (Nat.cast_nonneg m)) hv0.le
  have hsum : 0 ≤ Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i :=
    mul_nonneg Arithmetic.lcmConstant_pos.le (Finset.sum_nonneg (fun i _ =>
      div_nonneg zero_le_one (le_trans hmin.le (hwm i))))
  linarith only [h, hmain, hsum]

end
end PiNormality.ClearedMinor

theorem solution : type_of% @PiBaseBProof.PiNormality_ClearedMinor_selectedMinor_normalized_lower := @PiBaseBProof.PiNormality_ClearedMinor_selectedMinor_normalized_lower
