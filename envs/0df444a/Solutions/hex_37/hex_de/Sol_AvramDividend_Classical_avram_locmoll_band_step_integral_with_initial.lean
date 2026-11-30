-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_step_integral_with_initial
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:38:27.343043+00:00
-- url     : https://prove2.me/submissions/a839642f-e792-45aa-b9ab-40e998078992

import Mathlib
import Theorems.hex_37.hex_af.Thm_AvramDividend_Classical_avram_locmoll_band_step_indicator_value
import Theorems.hex_6b.hex_e3.Thm_AvramDividend_Classical_avram_locmoll_band_step_integral_weights
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (v : ℕ → ℝ) (N : ℕ) (H : ℝ)
    (hv : Monotone v) (h0 : v 0 = 0)
    (hsupp : ∀ᵐ t ∂μ, t ∈ Icc 0 H)
    (hc : ∀ t ∈ Ioc 0 H, ∃ i ∈ Finset.range N, t ∈ Ioc (v i) (v (i+1)) ∧
      ∀ j ∈ Finset.range N, t ∈ Ioc (v j) (v (j+1)) → j = i)
    (F : ℝ → ℝ) (f0 : ℝ) (f : ℕ → ℝ)
    (hf0 : F 0 = f0)
    (hf : ∀ i ∈ Finset.range N, ∀ᵐ t ∂μ, t ∈ Ioc (v i) (v (i+1)) → F t = f i) :
    (∫ t, F t ∂μ) = (μ {0}).toReal * f0 +
      ∑ i ∈ Finset.range N, (μ (Ioc (v i) (v (i+1)))).toReal * f i := by 
  classical
  let G : ℝ → ℝ := fun t => ∑ i ∈ Finset.range N,
    (Ioc (v i) (v (i+1))).indicator (fun _ => f i) t
  let Z : ℝ → ℝ := ({0} : Set ℝ).indicator (fun _ => f0)
  have hG : Integrable G μ := integrable_finsetSum _ (fun i _ => (integrable_const _).indicator measurableSet_Ioc)
  have hZ : Integrable Z μ := (integrable_const _).indicator (measurableSet_singleton _)
  have hall : ∀ᵐ t ∂μ, ∀ i ∈ Finset.range N, t ∈ Ioc (v i) (v (i+1)) → F t = f i := by
    rw [Filter.eventually_all_finset]
    exact hf
  have hEq : F =ᵐ[μ] fun t => Z t + G t := by
    filter_upwards [hsupp,hall] with t ht hh
    by_cases hz : t = 0
    · subst t
      have hG0 : G 0 = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact indicator_of_notMem (fun hi0 => (not_lt_of_ge (h0 ▸ hv (Nat.zero_le i))) hi0.1) _
      simp [Z,hG0,hf0]
    · have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      obtain ⟨i,hi,hv,hu⟩ := hc t ⟨hp,ht.2⟩
      have hGval := (avram_locmoll_band_step_indicator_value v N f).2 t i hi hv hu
      change G t = f i at hGval
      simp [Z,hz,hGval,hh i hi hv]
  rw [integral_congr_ae hEq,integral_add hZ hG]
  rw [show (∫ t, Z t ∂μ) = (μ {0}).toReal * f0 from by
    dsimp [Z]; rw [integral_indicator (measurableSet_singleton _),integral_const]
    simp only [Measure.real_def,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,smul_eq_mul]]
  rw [show (∫ t, G t ∂μ) = _ from avram_locmoll_band_step_integral_weights μ v N f]
