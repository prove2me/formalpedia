-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P13.thermalEntropyTightness
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T06:43:51.156026+00:00
-- url     : https://prove2.me/submissions/2e73115f-4f79-4715-a8c7-1fdf94e5bb4f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_22.hex_9e.Thm_QAlgorithms_Papers_Independent_Next46_P13_thermalFisherTightness
import Definitions.hex_cc.hex_65.Def_QAlgorithms_Papers_Independent_Next46_P13
noncomputable section

open Filter MeasureTheory

open scoped BigOperators ENNReal Topology

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

open QAlgorithms.Papers.Independent.Next46.P13

private lemma thermalLimit :
    Tendsto (fun n : ℝ => 4 * Real.pi * Real.rpow ((n + 1) / n) n *
      Real.log (Real.rpow ((n + 1) / n) (n + 1))) atTop (𝓝 (4 * Real.pi * Real.exp 1)) := by
  let r := fun n : ℝ => (n + 1) / n
  have h : (fun n : ℝ => 1 + 1/n) =ᶠ[atTop] r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    dsimp [r]
    rw [add_div, div_self hn.ne']
  have hp : Tendsto (fun n : ℝ => r n ^ n) atTop (𝓝 (Real.exp 1)) := by
    refine (Real.tendsto_one_add_div_rpow_exp 1).congr' ?_
    filter_upwards [h] with n he
    simp only [he]
  have hr : Tendsto r atTop (𝓝 1) := by
    refine Tendsto.congr' h ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hl : Tendsto (fun n : ℝ => Real.log (r n ^ n * r n)) atTop (𝓝 1) := by
    simpa using (hp.mul hr).log (by positivity)
  have hh := ((tendsto_const_nhds (x := 4 * Real.pi)).mul hp).mul hl
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  dsimp [r]
  rw [Real.rpow_add (by positivity : 0 < (n+1)/n), Real.rpow_one]

theorem solution :
    (∀ n : ℝ, 0 < n →
      B.ThermalRealized (2 * n + 1) ∧ C.fockEntropyNats (C.photonMeanThermalState n) ≠ ⊤ ∧
      FiniteDisplacementC2 (C.photonMeanThermalState n) ∧
      fisher (C.photonMeanThermalState n) = 4 * Real.pi * Real.log ((n + 1) / n) ∧
      thermalEntropyPower (C.photonMeanThermalState n) = Real.rpow (n + 1) (n + 1) / Real.rpow n n ∧
      fisher (C.photonMeanThermalState n) * thermalEntropyPower (C.photonMeanThermalState n) =
        4 * Real.pi * Real.rpow ((n + 1) / n) n *
          Real.log (Real.rpow ((n + 1) / n) (n + 1))) ∧
    Tendsto (fun n : ℝ => fisher (C.photonMeanThermalState n) * thermalEntropyPower (C.photonMeanThermalState n))
      atTop (nhds (4 * Real.pi * Real.exp 1)) := by
  have hform : ∀ n : ℝ, 0 < n →
      B.ThermalRealized (2 * n + 1) ∧ C.fockEntropyNats (C.photonMeanThermalState n) ≠ ⊤ ∧
      FiniteDisplacementC2 (C.photonMeanThermalState n) ∧
      fisher (C.photonMeanThermalState n) = 4 * Real.pi * Real.log ((n + 1) / n) ∧
      thermalEntropyPower (C.photonMeanThermalState n) = (n + 1) ^ (n + 1) / n ^ n ∧
      fisher (C.photonMeanThermalState n) * thermalEntropyPower (C.photonMeanThermalState n) =
        4 * Real.pi * ((n + 1) / n) ^ n *
          Real.log (((n + 1) / n) ^ (n + 1)) := by
    intro n hn
    obtain ⟨ht, _, he, hc, hf, _⟩ := thermalFisherTightness.1 n hn
    have hr : 0 < (n + 1) / n := by positivity
    have hg : 0 ≤ C.g n := by
      have hl := Real.log_nonneg ((one_le_div hn).mpr (by linarith : n ≤ n + 1))
      have ha := Real.log_nonneg (by linarith : 1 ≤ n + 1)
      unfold C.g
      rw [Real.log_div (by positivity) hn.ne'] at hl
      nlinarith [mul_nonneg hn.le hl]
    have hp : thermalEntropyPower (C.photonMeanThermalState n) =
        (n + 1) ^ (n + 1) / n ^ n := by
      rw [thermalEntropyPower, entropyReal, he, ENNReal.toReal_ofReal hg, C.g, Real.exp_sub,
        Real.rpow_def_of_pos (by positivity : 0 < n + 1), Real.rpow_def_of_pos hn]
      ring_nf
    refine ⟨ht, by rw [he]; exact ENNReal.ofReal_ne_top, hc, hf, hp, ?_⟩
    rw [hf, hp, Real.log_rpow hr, Real.div_rpow (by positivity) hn.le,
      Real.rpow_add (by positivity : 0 < n + 1), Real.rpow_one]
    ring
  refine ⟨hform, thermalLimit.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  exact (hform n hn).2.2.2.2.2.symm

end
