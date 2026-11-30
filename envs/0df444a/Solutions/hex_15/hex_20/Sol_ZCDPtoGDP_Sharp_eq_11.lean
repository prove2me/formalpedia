-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.eq_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:26.064486+00:00
-- url     : https://prove2.me/submissions/bec37c4e-c82d-4f39-a923-f72db940d796

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_32.hex_bb.Thm_ZCDPtoGDP_Sharp_Aux_phi_facts

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ZG_PHI11
open ZCDPtoGDP.Sharp

lemma sig_logit (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    Real.sigmoid (Real.log (p / (1 - p))) = p := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos h0 (by linarith))]
  have : 1 - p ≠ 0 := by linarith
  field_simp; ring

lemma tanh_half (a : ℝ) : Real.tanh (a / 2) = 2 * Real.sigmoid a - 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sigmoid_def]
  have h : Real.exp (-a) = Real.exp (-(a / 2)) * Real.exp (-(a / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h, Real.exp_neg]
  have he : 0 < Real.exp (a / 2) := Real.exp_pos _
  field_simp; ring

lemma half_le (m : ℝ) (hm : 0 ≤ m) : 1 / 2 ≤ stdNormalCDF (m / 2) := by
  obtain ⟨_, hsm, _, hneg, _⟩ := Aux.phi_facts
  have h0 : stdNormalCDF 0 = 1 / 2 := by
    have := hneg 0; rw [neg_zero] at this; linarith
  rw [← h0]; exact hsm.monotone (by linarith)

end ZG_PHI11

open ZCDPtoGDP.Sharp ZG_PHI11 in
theorem solution :
    (∀ m : ℝ, 0 ≤ m →
      let a := Real.log (stdNormalCDF (m / 2) / stdNormalCDF (-m / 2))
      0 ≤ a ∧ Real.sigmoid a = stdNormalCDF (m / 2) ∧
        2 * stdNormalQuantile (Real.sigmoid a) = m ∧
        a * Real.tanh (a / 2) = muZCDPInv m) ∧
    StrictMonoOn muZCDPInv (Set.Ici 0) := by
  obtain ⟨_, hsm, h01, hneg, _, _, _, hqc, _⟩ := Aux.phi_facts
  have hneg2 : ∀ m : ℝ, stdNormalCDF (-m / 2) = 1 - stdNormalCDF (m / 2) := fun m => by
    rw [neg_div, hneg]
  have hsig : ∀ m : ℝ, Real.sigmoid (Real.log (stdNormalCDF (m / 2) / stdNormalCDF (-m / 2)))
      = stdNormalCDF (m / 2) := fun m => by
    rw [hneg2]; exact sig_logit _ (h01 _).1 (h01 _).2
  have hB0 : ∀ m : ℝ, 0 ≤ m → 0 ≤ Real.log (stdNormalCDF (m / 2) / stdNormalCDF (-m / 2)) := by
    intro m hm
    apply Real.log_nonneg
    rw [le_div_iff₀ (h01 _).1, one_mul, hneg2]
    have := half_le m hm; linarith
  refine ⟨?_, ?_⟩
  · intro m hm
    refine ⟨hB0 m hm, hsig m, ?_, ?_⟩
    · show 2 * stdNormalQuantile (Real.sigmoid
        (Real.log (stdNormalCDF (m / 2) / stdNormalCDF (-m / 2)))) = m
      rw [hsig, hqc]; ring
    · show Real.log (stdNormalCDF (m / 2) / stdNormalCDF (-m / 2)) *
        Real.tanh (Real.log (stdNormalCDF (m / 2) / stdNormalCDF (-m / 2)) / 2) = muZCDPInv m
      rw [tanh_half, hsig, muZCDPInv]; ring
  · intro m1 hm1 m2 hm2 h12
    simp only [Set.mem_Ici] at hm1 hm2
    unfold muZCDPInv
    have hA : stdNormalCDF (m1 / 2) < stdNormalCDF (m2 / 2) := hsm (by linarith)
    have hA0 := half_le m1 hm1
    have hB : Real.log (stdNormalCDF (m1 / 2) / stdNormalCDF (-m1 / 2)) <
        Real.log (stdNormalCDF (m2 / 2) / stdNormalCDF (-m2 / 2)) := by
      apply Real.log_lt_log (div_pos (h01 _).1 (h01 _).1)
      rw [hneg2, hneg2]
      have h2 := h01 (m2 / 2); have h1 := h01 (m1 / 2)
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hB1 := hB0 m1 hm1
    have h1 : (2 * stdNormalCDF (m1 / 2) - 1) * Real.log (stdNormalCDF (m1 / 2) / stdNormalCDF (-m1 / 2))
        ≤ (2 * stdNormalCDF (m1 / 2) - 1) * Real.log (stdNormalCDF (m2 / 2) / stdNormalCDF (-m2 / 2)) :=
      mul_le_mul_of_nonneg_left hB.le (by linarith)
    have h2 : (2 * stdNormalCDF (m1 / 2) - 1) * Real.log (stdNormalCDF (m2 / 2) / stdNormalCDF (-m2 / 2))
        < (2 * stdNormalCDF (m2 / 2) - 1) * Real.log (stdNormalCDF (m2 / 2) / stdNormalCDF (-m2 / 2)) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    linarith
