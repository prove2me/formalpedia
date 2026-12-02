-- Prove2me | solution 1 for Besicovitch.exists_mem_diagonal_uniformDensitySet_of_lt_lowerOneDensity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:23.325045+00:00
-- url     : https://prove2.me/submissions/48901017-c206-43cc-8cca-743eb181e899

module
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
public import Definitions.hex_d8.hex_68.Def_Besicovitch_Measure_UniformDensityCompact
public import Theorems.hex_92.hex_e5.Thm_Besicovitch_monotone_uniformDensitySet
public import Theorems.hex_b1.hex_b4.Thm_Besicovitch_uniformDensitySet_mono_level
public import Theorems.hex_79.hex_7e.Thm_Besicovitch_exists_mem_uniformDensitySet_of_lt_lowerOneDensity


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable [BorelSpace X]
namespace Besicovitch
theorem _root_.solution
    {A : Set X}
    {x : X} {sigma : ℝ} (hx : x ∈ A) (hsigma : 0 ≤ sigma)
    (hdensity : ENNReal.ofReal sigma < lowerOneDensity A x) :
    ∃ n : ℕ, x ∈ uniformDensitySet (μH[1].restrict A) A
      (sigma + 1 / (n + 1 : ℝ)) n := by
  have hgap : ∃ k : ℕ,
      ENNReal.ofReal (sigma + 1 / (k + 1 : ℝ)) < lowerOneDensity A x := by
    by_cases htop : lowerOneDensity A x = ∞
    · refine ⟨0, ?_⟩
      rw [htop]
      exact ENNReal.ofReal_lt_top
    · have hsigma_real : sigma < (lowerOneDensity A x).toReal := by
        have hreal := (ENNReal.toReal_lt_toReal (by simp) htop).2 hdensity
        simpa [ENNReal.toReal_ofReal hsigma] using hreal
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hsigma_real)
      refine ⟨k, ?_⟩
      apply (ENNReal.toReal_lt_toReal (by simp) htop).1
      rw [ENNReal.toReal_ofReal (by positivity)]
      linarith
  obtain ⟨k, hk⟩ := hgap
  have hlevel_nonneg : 0 ≤ sigma + 1 / (k + 1 : ℝ) := by positivity
  obtain ⟨m, hm⟩ :=
    exists_mem_uniformDensitySet_of_lt_lowerOneDensity hx hlevel_nonneg hk
  let n := max k m
  refine ⟨n, ?_⟩
  apply monotone_uniformDensitySet _ _ _ (le_max_right k m)
  apply uniformDensitySet_mono_level ?_ hm
  have hone : 1 / (n + 1 : ℝ) ≤ 1 / (k + 1 : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right (le_max_left k m) 1
  linarith
end Besicovitch
