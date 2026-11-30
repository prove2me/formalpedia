-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.Aux.kzcdp_sym_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:26:17.107966+00:00
-- url     : https://prove2.me/submissions/add6ebcb-14a4-4c9e-8b5e-d96dfcef65f7

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_a1.hex_ca.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi_logit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZG_BERN4
open ZCDPtoGDP.Sharp

lemma hasDerivAt_h (x : ℝ) : HasDerivAt hFun (Real.tanh (x / 2) / 2) x := by
  have hc := Real.cosh_pos (x / 2)
  have h := (((hasDerivAt_id' x).div_const 2).cosh).log hc.ne'
  unfold hFun
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]; ring

lemma h_even (x : ℝ) : hFun (-x) = hFun x := by
  unfold hFun; rw [neg_div, Real.cosh_neg]

lemma coe_max' (a b : ℝ) : max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) :=
  (Monotone.map_max EReal.coe_strictMono.monotone).symm

lemma term_le (d η : ℝ) (hη : 1 < η) :
    (((η⁻¹ * ((hFun ((2 * η - 1) * d) - hFun d) / (η - 1))) : ℝ) : EReal) ≤
      kZCDP (Real.sigmoid (-d)) (Real.sigmoid d) := by
  unfold kZCDP
  refine le_trans ?_ (le_iSup _ ⟨η, hη⟩)
  simp only
  rw [ZCDPtoGDP.Sharp.Aux.bern_renyi_logit _ _ _ hη, ZCDPtoGDP.Sharp.Aux.bern_renyi_logit _ _ _ hη,
    coe_max', ← EReal.coe_mul, EReal.coe_le_coe_iff]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (by linarith))
  refine le_trans (le_of_eq ?_) (le_max_left _ _)
  rw [show η * -d + (1 - η) * d = -((2 * η - 1) * d) by ring, h_even, h_even]
  ring

lemma tendsto_term (d : ℝ) :
    Tendsto (fun η : ℝ => η⁻¹ * ((hFun ((2 * η - 1) * d) - hFun d) / (η - 1))) (𝓝[>] 1)
      (𝓝 (d * Real.tanh (d / 2))) := by
  have hφ : HasDerivAt (fun η : ℝ => hFun ((2 * η - 1) * d))
      (Real.tanh ((2 * 1 - 1) * d / 2) / 2 * (2 * d)) 1 := by
    have := (hasDerivAt_h ((2 * 1 - 1) * d)).comp (1 : ℝ)
      ((((hasDerivAt_id' (1 : ℝ)).const_mul 2).sub_const 1).mul_const d)
    refine this.congr_deriv ?_
    ring
  have hs := hasDerivAt_iff_tendsto_slope.1 hφ
  have hs' := hs.mono_left (nhdsWithin_mono _ (fun x (hx : 1 < x) => ne_of_gt hx))
  have hinv : Tendsto (fun η : ℝ => η⁻¹) (𝓝[>] 1) (𝓝 1) := by
    have := (tendsto_inv₀ (one_ne_zero (α := ℝ))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa using this
  have := hinv.mul hs'
  rw [one_mul] at this
  convert this using 2 with η
  · simp only [slope_def_field]
    rw [show 2 * (1:ℝ) - 1 = 1 by norm_num, one_mul]
  · rw [show (2 * 1 - 1) * d / 2 = d / 2 by ring]; ring

end ZG_BERN4

open ZCDPtoGDP.Sharp in
theorem solution (d : ℝ) (hd : 0 ≤ d) :
    ((d * Real.tanh (d / 2) : ℝ) : EReal) ≤ kZCDP (Real.sigmoid (-d)) (Real.sigmoid d) := by
  have ht : Tendsto (fun η : ℝ => (((η⁻¹ * ((hFun ((2 * η - 1) * d) - hFun d) / (η - 1))) : ℝ) :
      EReal)) (𝓝[>] 1) (𝓝 ((d * Real.tanh (d / 2) : ℝ) : EReal)) :=
    EReal.tendsto_coe.2 (ZG_BERN4.tendsto_term d)
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact ZG_BERN4.term_le d η hη
