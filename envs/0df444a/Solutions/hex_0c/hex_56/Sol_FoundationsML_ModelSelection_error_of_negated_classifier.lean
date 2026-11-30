-- Prove2me | solution 1 for FoundationsML.ModelSelection.error_of_negated_classifier
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:08:07.381426+00:00
-- url     : https://prove2.me/submissions/23043328-d0a5-4884-99d2-21e6a1f0d171

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection.NegAux
open FoundationsML.ModelSelection

lemma genErr_neg {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hcm : Measurable c) (hhm : Measurable h) :
    GeneralizationError D c (fun x => -h x) = 1 - GeneralizationError D c h := by
  unfold GeneralizationError
  have hs : {x | -h x ≠ c x} = {x | h x ≠ c x}ᶜ := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_not]
    rcases hc x with h1 | h1 <;> rcases hh x with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hms : MeasurableSet {x | h x ≠ c x} := (measurableSet_eq_fun hhm hcm).compl
  rw [hs, prob_compl_eq_one_sub hms,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

lemma empErr_neg {X : Type*} {m : ℕ} (hm : 0 < m) (S : Fin m → X)
    (c h : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    EmpiricalError S c (fun x => -h x) = 1 - EmpiricalError S c h := by
  classical
  unfold EmpiricalError
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hfilt : Finset.univ.filter (fun i : Fin m => -h (S i) ≠ c (S i)) =
      Finset.univ.filter (fun i : Fin m => ¬ (h (S i) ≠ c (S i))) := by
    apply Finset.filter_congr; intro i _
    rcases hc (S i) with h1 | h1 <;> rcases hh (S i) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  rw [hfilt]
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin m => h (S i) ≠ c (S i))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have h2 : ((Finset.univ.filter (fun i : Fin m => ¬ (h (S i) ≠ c (S i)))).card : ℝ) =
      m - ((Finset.univ.filter (fun i : Fin m => h (S i) ≠ c (S i))).card : ℝ) := by
    have h3 := congrArg (fun n : ℕ => (n : ℝ)) this
    push_cast at h3; linarith
  rw [h2]; field_simp

end FoundationsML.ModelSelection.NegAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.NegAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hcm : Measurable c) (hhm : Measurable h) :
    GeneralizationError D c (fun x => -h x) = 1 - GeneralizationError D c h ∧
    ∀ (m : ℕ), 0 < m → ∀ S : Fin m → X,
      EmpiricalError S c (fun x => -h x) = 1 - EmpiricalError S c h :=
  ⟨genErr_neg D c h hc hh hcm hhm, fun _ hm S => empErr_neg hm S c h hc hh⟩
