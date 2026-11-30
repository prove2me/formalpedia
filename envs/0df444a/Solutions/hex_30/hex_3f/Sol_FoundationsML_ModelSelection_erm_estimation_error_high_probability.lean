-- Prove2me | solution 1 for FoundationsML.ModelSelection.erm_estimation_error_high_probability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:19:11.535121+00:00
-- url     : https://prove2.me/submissions/abf4b455-a0ba-4ecb-901b-ad940afa7afb

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_73.hex_93.Thm_FoundationsML_ModelSelection_binary_uniform_deviation_two_sided_pointwise
import Theorems.hex_88.hex_0e.Thm_FoundationsML_ModelSelection_erm_excess_le_two_sup_deviation

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (erm : (Fin m → X) → (X → ℝ)) (herm_mem : ∀ S, erm S ∈ H)
    (herm_min : ∀ S, ∀ h ∈ H, EmpiricalError S c (erm S) ≤ EmpiricalError S c h)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X |
        GeneralizationError D c (erm S) - sInf (GeneralizationError D c '' H) ≤
          2 * RademacherComplexity D H m + 2 * Real.sqrt (Real.log (2 / δ) / (2 * m))}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set Rm := RademacherComplexity D H m
  set t := Real.sqrt (Real.log (2 / δ) / (2 * m))
  obtain ⟨MG, PG⟩ := binary_uniform_deviation_two_sided_pointwise D c hc hc_meas H hHne hH hH_meas
    H0 hH0c hH0s hH0d m hm δ hδ hδ1
  set G := {S : Fin m → X | ∀ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h| ≤ Rm + t}
  have hsub : G ⊆ {S : Fin m → X |
      GeneralizationError D c (erm S) - sInf (GeneralizationError D c '' H) ≤ 2 * Rm + 2 * t} := by
    intro S hG
    have hG' : ∀ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h| ≤ Rm + t := hG
    simp only [Set.mem_ofPred_eq]
    obtain ⟨h0, hh0⟩ := hHne
    have ha : 0 ≤ Rm + t := le_trans (abs_nonneg _) (hG' h0 hh0)
    have hsup : (⨆ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h|) ≤ Rm + t :=
      Real.iSup_le (fun h => Real.iSup_le (fun hh => hG' h hh) ha) ha
    have key := erm_excess_le_two_sup_deviation D c H ⟨h0, hh0⟩ m S (erm S) (herm_mem S)
      (herm_min S)
    linarith
  show 1 - δ ≤ μ.real _
  exact le_trans PG (measureReal_mono hsub)
