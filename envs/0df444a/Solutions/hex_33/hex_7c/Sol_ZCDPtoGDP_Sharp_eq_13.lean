-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.eq_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:26:17.019063+00:00
-- url     : https://prove2.me/submissions/eab74446-1e0b-4dbb-a440-19b65d49bd3e

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_a1.hex_ca.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi_logit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ZG_BERN5
open ZCDPtoGDP.Sharp

lemma h_even (x : ℝ) : hFun (-x) = hFun x := by
  unfold hFun; rw [neg_div, Real.cosh_neg]

lemma coe_max' (a b : ℝ) : max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) :=
  (Monotone.map_max EReal.coe_strictMono.monotone).symm

lemma real_eq (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (1 + c / d)⁻¹ * ((hFun ((1 + c / d) * (c - d) + (1 - (1 + c / d)) * (c + d)) -
      (1 + c / d) * hFun (c - d) - (1 - (1 + c / d)) * hFun (c + d)) / (1 + c / d - 1)) =
      d / c * (hFun (c + d) - hFun (c - d)) := by
  have e : (1 + c / d) * (c - d) + (1 - (1 + c / d)) * (c + d) = -(c + d) := by
    field_simp; ring
  rw [e, h_even]
  have h1 : (1 + c / d) ≠ 0 := by positivity
  have h2 : (1 + c / d - 1) = c / d := by ring
  rw [h2]
  field_simp
  ring

end ZG_BERN5

open ZCDPtoGDP.Sharp in
theorem solution (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    let p := Real.sigmoid (c - d)
    let q := Real.sigmoid (c + d)
    let ηs := 1 + c / d
    1 < ηs ∧
      ((ηs⁻¹ : ℝ) : EReal) * renyiDiv ηs (bern p) (bern q) ≤ kZCDP p q ∧
      ((ηs⁻¹ : ℝ) : EReal) * renyiDiv ηs (bern p) (bern q) = ((kBound c d : ℝ) : EReal) := by
  intro p q ηs
  have hη : 1 < ηs := by
    show 1 < 1 + c / d
    have : 0 < c / d := div_pos hc hd
    linarith
  refine ⟨hη, ?_, ?_⟩
  · unfold kZCDP
    refine le_trans ?_ (le_iSup _ ⟨ηs, hη⟩)
    simp only [p, q]
    rw [ZCDPtoGDP.Sharp.Aux.bern_renyi_logit _ _ _ hη, ZCDPtoGDP.Sharp.Aux.bern_renyi_logit _ _ _ hη,
      ZG_BERN5.coe_max', ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.2 (by linarith))
  · simp only [p, q]
    rw [ZCDPtoGDP.Sharp.Aux.bern_renyi_logit _ _ _ hη, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    unfold kBound
    rw [if_neg hc.ne']
    exact ZG_BERN5.real_eq c d hc hd
