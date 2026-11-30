-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_fixed_comparator_failure_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:33:07.74644+00:00
-- url     : https://prove2.me/submissions/db6d6c87-654b-4f59-9e7e-79c10660564c

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex
import Theorems.hex_0a.hex_8f.Thm_FoundationsML_ModelSelection_srm_all_classes_event_measurable
import Theorems.hex_8e.hex_96.Thm_FoundationsML_ModelSelection_single_hypothesis_empirical_upper
import Theorems.hex_e1.hex_1a.Thm_FoundationsML_ModelSelection_rademacher_complexity_nonneg_binary

open MeasureTheory

namespace FoundationsML.ModelSelection.FCFMAux
open FoundationsML.ModelSelection

lemma compl_le_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) {d : ℝ} (h : 1 - d ≤ (μ s).toReal) :
    μ sᶜ ≤ ENNReal.ofReal d := by
  rw [prob_compl_eq_one_sub hs]
  rw [← ENNReal.ofReal_toReal (a := 1 - μ s) (by simp)]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]; linarith

lemma leastIndex_spec {X Y : Type*} (Hk : ℕ → Set (X → Y)) (h : X → Y)
    (hh : ∃ k, 1 ≤ k ∧ h ∈ Hk k) : 1 ≤ LeastIndex Hk h ∧ h ∈ Hk (LeastIndex Hk h) :=
  Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ h ∈ Hk k}) hh

end FoundationsML.ModelSelection.FCFMAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.FCFMAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hHk_dev : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X =>
      sSup ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' Hk k)))
    (hHk_ghost : ∀ k, 1 ≤ k → Measurable (fun q : (Fin m → X) × (Fin m → X) =>
      sSup ((fun h => EmpiricalError q.2 c h - EmpiricalError q.1 c h) '' Hk k)))
    (hSRM : (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ S, ∃ k, 1 ≤ k ∧ hSRM S ∈ Hk k)
    (hSRM_min : ∀ S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (h : X → ℝ) (hh : h ∈ ⋃ k ≥ 1, Hk k) (ε : ℝ) (hε : 0 < ε) :
    Measure.pi (fun _ : Fin m => D) {S : Fin m → X |
        GeneralizationError D c h + 2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
          Real.sqrt (Real.log (LeastIndex Hk h) / m) + ε < GeneralizationError D c (hSRM S)} ≤
      ENNReal.ofReal (3 * Real.exp (-((m : ℝ) * ε ^ 2 / 2))) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set a := Real.exp (-((m : ℝ) * ε ^ 2 / 2)) with ha
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := by
    rw [ha, Real.exp_lt_one_iff]
    have : 0 < (m : ℝ) * ε ^ 2 / 2 := by positivity
    linarith
  obtain ⟨hAm, hAc⟩ := FoundationsML.ModelSelection.srm_all_classes_event_measurable D c
    hc hc_meas Hk hHk hHk_meas m hm hHk_sup hHk_dev hHk_ghost ε hε
  set Aall := {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ g ∈ Hk k, GeneralizationError D c g ≤
      EmpiricalError S c g + RademacherComplexity D (Hk k) m +
        (ε / 2 + Real.sqrt (Real.log k / m))} with hAall
  simp only [Set.mem_iUnion] at hh
  obtain ⟨k1, hk1, hhk1⟩ := hh
  obtain ⟨kh1, hkh⟩ := leastIndex_spec Hk h ⟨k1, hk1, hhk1⟩
  have hpm := hHk _ kh1 h hkh
  have hmeas := hHk_meas _ kh1 h hkh
  have hB := FoundationsML.ModelSelection.single_hypothesis_empirical_upper D c hc hc_meas h hpm
    hmeas m hm a ha0 ha1
  have hsqrt : Real.sqrt (Real.log (1 / a) / (2 * m)) = ε / 2 := by
    rw [ha, one_div, ← Real.exp_neg, Real.log_exp, neg_neg,
      show (m : ℝ) * ε ^ 2 / 2 / (2 * m) = (ε / 2) ^ 2 by field_simp]
    exact Real.sqrt_sq (by linarith)
  rw [hsqrt] at hB
  set B := {S : Fin m → X | EmpiricalError S c h ≤ GeneralizationError D c h + ε / 2} with hBdef
  have hBc := compl_le_of_prob μ hB.1 hB.2
  have hRk : 0 ≤ RademacherComplexity D (Hk (LeastIndex Hk h)) m :=
    FoundationsML.ModelSelection.rademacher_complexity_nonneg_binary D m _ ⟨h, hkh⟩ (hHk _ kh1)
  have hsub : {S : Fin m → X |
      GeneralizationError D c h + 2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
        Real.sqrt (Real.log (LeastIndex Hk h) / m) + ε < GeneralizationError D c (hSRM S)} ⊆
      Aallᶜ ∪ Bᶜ := by
    intro S hS
    by_contra hcon
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hcon
    obtain ⟨hA, hBS⟩ := hcon
    obtain ⟨k0, hk0⟩ := leastIndex_spec Hk (hSRM S) (hSRM_mem S)
    have h1 := hA _ k0 _ hk0
    have h2 := hSRM_min S (LeastIndex Hk h) kh1 h hkh
    simp only [hBdef, Set.mem_setOf_eq] at hBS
    simp only [Set.mem_setOf_eq] at hS
    linarith
  calc μ _ ≤ μ (Aallᶜ ∪ Bᶜ) := measure_mono hsub
    _ ≤ μ Aallᶜ + μ Bᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * a) + ENNReal.ofReal a := add_le_add hAc hBc
    _ = ENNReal.ofReal (3 * a) := by
        rw [← ENNReal.ofReal_add (by positivity) ha0.le]; congr 1; ring
