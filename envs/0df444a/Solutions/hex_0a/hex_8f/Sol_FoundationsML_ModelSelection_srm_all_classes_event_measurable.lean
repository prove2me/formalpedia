-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_all_classes_event_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:16.673182+00:00
-- url     : https://prove2.me/submissions/c4d9a02a-1f26-43b9-b528-119d55bbf5ca

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_ad.hex_57.Thm_FoundationsML_ModelSelection_binary_uniform_deviation_measurable
import Theorems.hex_25.hex_4e.Thm_FoundationsML_ModelSelection_srm_union_bound_weight
import Theorems.hex_73.hex_e0.Thm_FoundationsML_ModelSelection_weighted_union_bound_inverse_square

open MeasureTheory

namespace FoundationsML.ModelSelection.PCEAux

lemma compl_le_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) {d : ℝ} (h : 1 - d ≤ (μ s).toReal) :
    μ sᶜ ≤ ENNReal.ofReal d := by
  rw [prob_compl_eq_one_sub hs]
  rw [← ENNReal.ofReal_toReal (a := 1 - μ s) (by simp)]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]; linarith

end FoundationsML.ModelSelection.PCEAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.PCEAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hHk_dev : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X =>
      sSup ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' Hk k)))
    (hHk_ghost : ∀ k, 1 ≤ k → Measurable (fun q : (Fin m → X) × (Fin m → X) =>
      sSup ((fun h => EmpiricalError q.2 c h - EmpiricalError q.1 c h) '' Hk k)))
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          (ε / 2 + Real.sqrt (Real.log k / m))} ∧
    Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k,
        GeneralizationError D c h ≤ EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          (ε / 2 + Real.sqrt (Real.log k / m))}ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-((m : ℝ) * ε ^ 2 / 2))) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set A : ℕ → Set (Fin m → X) := fun k => {S | ∀ h ∈ Hk k, GeneralizationError D c h ≤
      EmpiricalError S c h + RademacherComplexity D (Hk k) m +
        (ε / 2 + Real.sqrt (Real.log k / m))} with hA
  have hAk : ∀ k, 1 ≤ k → MeasurableSet (A k) ∧
      μ (A k)ᶜ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) * ε ^ 2 / 2)) / (k : ℝ) ^ 2) := by
    intro k hk
    by_cases hne : (Hk k).Nonempty
    · set t := ε / 2 + Real.sqrt (Real.log k / m) with ht
      have htpos : 0 < t := by simp only [ht]; positivity
      set dk := Real.exp (-(2 * m * t ^ 2)) with hdk
      have hdk0 : 0 < dk := Real.exp_pos _
      have hdk1 : dk < 1 := by
        rw [hdk, Real.exp_lt_one_iff]
        have : 0 < 2 * (m : ℝ) * t ^ 2 := by positivity
        linarith
      have hdk_le : dk ≤ Real.exp (-((m : ℝ) * ε ^ 2 / 2)) / (k : ℝ) ^ 2 :=
        FoundationsML.ModelSelection.srm_union_bound_weight m hm k hk ε hε.le
      have hUD := FoundationsML.ModelSelection.binary_uniform_deviation_measurable D c hc hc_meas
        (Hk k) hne (hHk k hk) (hHk_meas k hk) m hm (hHk_sup k hk) (hHk_dev k hk)
        (hHk_ghost k hk) dk hdk0 hdk1
      have hsqrt : Real.sqrt (Real.log (1 / dk) / (2 * m)) = t := by
        rw [hdk, one_div, ← Real.exp_neg, Real.log_exp, neg_neg]
        rw [show 2 * (m : ℝ) * t ^ 2 / (2 * m) = t ^ 2 by field_simp]
        exact Real.sqrt_sq htpos.le
      rw [hsqrt] at hUD
      exact ⟨hUD.1, (compl_le_of_prob μ hUD.1 hUD.2).trans (ENNReal.ofReal_le_ofReal hdk_le)⟩
    · have : A k = Set.univ := by
        ext S; simp only [hA, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        intro h hh; exact absurd ⟨h, hh⟩ hne
      rw [this]; simp
  have hset : {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k, GeneralizationError D c h ≤
      EmpiricalError S c h + RademacherComplexity D (Hk k) m +
        (ε / 2 + Real.sqrt (Real.log k / m))} = ⋂ k : ℕ, A (k + 1) := by
    ext S
    simp only [Set.mem_setOf_eq, Set.mem_iInter, hA]
    constructor
    · intro H k; exact_mod_cast H (k + 1) (by omega)
    · intro H k hk
      have := H (k - 1)
      rwa [Nat.sub_add_cancel hk] at this
  rw [hset]
  refine ⟨MeasurableSet.iInter (fun k => (hAk (k + 1) (by omega)).1), ?_⟩
  exact FoundationsML.ModelSelection.weighted_union_bound_inverse_square μ A
    (Real.exp (-((m : ℝ) * ε ^ 2 / 2))) (Real.exp_pos _).le (fun k hk => (hAk k hk).2)
