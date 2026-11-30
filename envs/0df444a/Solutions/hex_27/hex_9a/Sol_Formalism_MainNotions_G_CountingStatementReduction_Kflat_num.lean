-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.Kflat_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:07:05.419688+00:00
-- url     : https://prove2.me/submissions/0dbab846-d838-4d8a-b7cf-cf35f9caf28e

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (A k Y La b' xa pp Yb N : ℝ) (r s : ℕ) (hkr : k = (r : ℝ) + 1) (hY : 1 ≤ Y)
    (hpk : k ^ 2 * Y ^ 2 ≤ pp) (hN : 1 ≤ N) (hLa0 : 0 ≤ La) (hb' : 0 < b') (hYb1 : 1 ≤ Yb)
    (hLak : 2 * Yb * N * La < k) (hA : 0 < A) (hpa : pp < A / b') (hxa0 : 0 ≤ xa) (hxa : xa ≤ 2 * (La * b' / k))
    (hs : (s : ℝ) ≤ Y) :
    ((((⌊A + A / (k * Y) + xa⌋₊ : ℕ) : ℝ) / A) ^ r) ^ s ≤ Real.exp 3 := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hs0' : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hk1 : (1 : ℝ) ≤ k := by rw [hkr]; linarith
  have hLk : La ≤ k := by
    have h2 : (1 : ℝ) ≤ 2 * Yb * N := by nlinarith
    have h3 : La ≤ 2 * Yb * N * La := by nlinarith [mul_le_mul_of_nonneg_right h2 hLa0]
    linarith
  have hpb : pp * b' < A := (lt_div_iff₀ hb').1 hpa
  have hxb : xa ≤ 2 * b' := by
    have h1 : La * b' / k ≤ b' := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hkY : (0 : ℝ) < k * Y := by positivity
  have hsr : (s : ℝ) * (r : ℝ) ≤ k * Y := by
    have : (r : ℝ) ≤ k := by rw [hkr]; linarith
    nlinarith
  have hkY1 : (1 : ℝ) ≤ k * Y := by nlinarith
  have hkk : k * Y ≤ k ^ 2 * Y ^ 2 := by nlinarith
  set δ : ℝ := 1 / (k * Y) + xa / A with hδ
  have hhi : ((⌊A + A / (k * Y) + xa⌋₊ : ℕ) : ℝ) ≤ A + A / (k * Y) + xa :=
    Nat.floor_le (by positivity)
  have hq : ((⌊A + A / (k * Y) + xa⌋₊ : ℕ) : ℝ) / A ≤ Real.exp δ := by
    have h1 : ((⌊A + A / (k * Y) + xa⌋₊ : ℕ) : ℝ) / A ≤ δ + 1 := by
      rw [div_le_iff₀ hA, hδ]
      have e : (1 / (k * Y) + xa / A + 1) * A = A + A / (k * Y) + xa := by
        field_simp
        ring
      rw [e]
      exact hhi
    exact h1.trans (Real.add_one_le_exp δ)
  have hq0 : (0 : ℝ) ≤ ((⌊A + A / (k * Y) + xa⌋₊ : ℕ) : ℝ) / A := by positivity
  have hpow : ((((⌊A + A / (k * Y) + xa⌋₊ : ℕ) : ℝ) / A) ^ r) ^ s ≤ (Real.exp δ ^ r) ^ s :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hq0 hq _) _
  refine hpow.trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have t1 : (s : ℝ) * (r : ℝ) * (1 / (k * Y)) ≤ 1 := by
    rw [mul_one_div, div_le_one hkY]
    exact hsr
  have t2 : (s : ℝ) * (r : ℝ) * (xa / A) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hA]
    have h1 : (s : ℝ) * (r : ℝ) * xa ≤ (k * Y) * (2 * b') :=
      mul_le_mul hsr hxb hxa0 hkY.le
    have h2 : (k * Y) * b' ≤ pp * b' := mul_le_mul_of_nonneg_right (hkk.trans hpk) hb'.le
    nlinarith
  have e : (s : ℝ) * ((r : ℝ) * δ) =
      (s : ℝ) * (r : ℝ) * (1 / (k * Y)) + (s : ℝ) * (r : ℝ) * (xa / A) := by
    rw [hδ]; ring
  rw [e]
  linarith
end Formalism.MainNotions.G.CountingStatementReduction
