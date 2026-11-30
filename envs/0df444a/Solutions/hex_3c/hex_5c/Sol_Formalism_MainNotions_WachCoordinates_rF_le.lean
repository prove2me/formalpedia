-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.rF_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:17:22.420559+00:00
-- url     : https://prove2.me/submissions/45be8af9-88e5-49a5-b827-fcebfaed6ace

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
import Theorems.hex_95.hex_ee.Thm_Formalism_MainNotions_WachCoordinates_summable_nine_pow_mul_inv_sq_succ
import Theorems.hex_92.hex_73.Thm_Formalism_TruncatedSeriesCounting_WachCoordinates_remainder_bound_of_tsum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (l : ℕ) (hl : 3 ≤ l) (n : ℕ) [NeZero n] (H : ZMod n → ℕ) (G h j : ℕ) (c : ZMod n)
    (h1 : 1 ≤ h) (hH : ∀ x, H x ≤ 2 * h)
    (hG : ∀ k : ℕ, 1 ≤ k → k ≤ j → H (c + (k : ZMod n)) ≤ 2 * G) :
    (rF l n H c : ℝ) ≤
      20 * ((G : ℝ) / l + (h : ℝ) / ((l : ℝ) - 1) ^ (j + 1) + Real.logb l h + 1) := by
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have hHm : Hmax n H ≤ 2 * h := Finset.sup_le fun x _ => hH x
  have hcc : ccPar l (Hmax n H) ≤ ⌈1 + Real.logb l (2 * (h : ℝ) + 1)⌉₊ := by
    unfold ccPar
    apply Nat.ceil_mono
    have : Real.logb l ((Hmax n H : ℝ) + 1) ≤ Real.logb l (2 * (h : ℝ) + 1) := by
      apply Real.logb_le_logb_of_le (by linarith) (by positivity)
      have : (Hmax n H : ℝ) ≤ 2 * h := by exact_mod_cast hHm
      linarith
    linarith
  have hccR : (ccPar l (Hmax n H) : ℝ) ≤ (⌈1 + Real.logb l (2 * (h : ℝ) + 1)⌉₊ : ℝ) := by
    exact_mod_cast hcc
  have hs0 : 0 ≤ sBd l n H c := by
    unfold sBd
    apply tsum_nonneg
    intro a
    apply div_nonneg
    · positivity
    · apply pow_nonneg; linarith
  have hs : sBd l n H c ≤ ∑' a : ℕ, ((H (c + ((a + 1 : ℕ) : ZMod n)) : ℝ) +
        (⌈1 + Real.logb l (2 * (h : ℝ) + 1)⌉₊ : ℝ) + 3) / ((l : ℝ) - 1) ^ a := by
    unfold sBd
    apply Summable.tsum_le_tsum _ (summable_nine_pow_mul_inv_sq_succ l hl n H h c _ (by positivity) hH)
      (summable_nine_pow_mul_inv_sq_succ l hl n H h c _ (by positivity) hH)
    intro a
    apply div_le_div_of_nonneg_right
    · linarith
    · apply pow_nonneg; linarith
  refine Formalism.TruncatedSeriesCounting.WachCoordinates.remainder_bound_of_tsum l hl n H G h j c (sBd l n H c) (rF l n H c) h1 hH hG hs ?_
  unfold rF
  push_cast
  have hq : 0 ≤ (l : ℝ) / ((l : ℝ) - 1) ^ 2 := by positivity
  have hm0 : 0 ≤ min (⌊sBd l n H c⌋₊ : ℝ) (Hmax n H : ℝ) := le_min (by positivity) (by positivity)
  have hm : min (⌊sBd l n H c⌋₊ : ℝ) (Hmax n H : ℝ) ≤ sBd l n H c :=
    le_trans (min_le_left _ _) (Nat.floor_le hs0)
  have hfl : (⌊min (⌊sBd l n H c⌋₊ : ℝ) (Hmax n H : ℝ) * l / ((l : ℝ) - 1) ^ 2⌋₊ : ℝ) ≤
      min (⌊sBd l n H c⌋₊ : ℝ) (Hmax n H : ℝ) * l / ((l : ℝ) - 1) ^ 2 := by
    apply Nat.floor_le
    rw [mul_div_assoc]; exact mul_nonneg hm0 hq
  have hmul : min (⌊sBd l n H c⌋₊ : ℝ) (Hmax n H : ℝ) * l / ((l : ℝ) - 1) ^ 2 ≤
      sBd l n H c * l / ((l : ℝ) - 1) ^ 2 := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right hm hq
  linarith
end Formalism.MainNotions.WachCoordinates
