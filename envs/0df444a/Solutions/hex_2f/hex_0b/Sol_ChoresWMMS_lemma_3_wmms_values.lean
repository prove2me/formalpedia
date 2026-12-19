-- Prove2me | solution 1 for ChoresWMMS.lemma_3_wmms_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:36:15.584992+00:00
-- url     : https://prove2.me/submissions/35a7c37c-d67c-4e26-8430-a2f370744b49

import Definitions.hex_e0.hex_e9.Def_ChoresWMMS_Lemma3Instances

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace L3W

open Finset

theorem sum_bundles (I : Instance (Fin 2) (Fin 3)) (i : Fin 2) (A : Fin 3 → Fin 2) :
    ∑ j, I.cost i (bundle A j) = I.cost i univ := by
  unfold Instance.cost bundle
  exact Finset.sum_fiberwise univ A (fun e => I.v i e)

/-- If agent `i`'s total cost equals the total weight and some partition puts at most `w_j`
into every bundle, then `WMMS_i = w_i`. -/
theorem wmms_eq_w (I : Instance (Fin 2) (Fin 3)) (hw : ∀ j, 0 < I.w j) (i : Fin 2)
    (htot : I.cost i univ = ∑ l, I.w l) (A : Fin 3 → Fin 2)
    (hA : ∀ j, I.cost i (bundle A j) ≤ I.w j) : WMMS I i = I.w i := by
  have hW : 0 < ∑ l, I.w l := Finset.sum_pos (fun l _ => hw l) univ_nonempty
  unfold WMMS
  conv_rhs => rw [← mul_one (I.w i)]
  congr 1
  apply le_antisymm
  · refine le_trans (Finset.inf'_le _ (Finset.mem_univ A)) ?_
    apply Finset.sup'_le
    intro j _
    rw [div_le_one (hw j)]; exact hA j
  · apply Finset.le_inf'
    intro B _
    by_contra hlt
    push Not at hlt
    have hb : ∀ j, I.cost i (bundle B j) < I.w j := by
      intro j
      have := Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (Finset.mem_univ j)
      have h2 : I.cost i (bundle B j) / I.w j < 1 := lt_of_le_of_lt this hlt
      rwa [div_lt_one (hw j)] at h2
    have := Finset.sum_lt_sum_of_nonempty univ_nonempty (fun j _ => hb j)
    rw [sum_bundles I i B, htot] at this
    exact lt_irrefl _ this

end L3W
end ChoresWMMS

open ChoresWMMS ChoresWMMS.L3W Finset in
theorem solution (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) :
    (lemma3I1 α t).Valid ∧ WMMS (lemma3I1 α t) 0 = α * t ∧ WMMS (lemma3I1 α t) 1 = t ∧
    (lemma3I2 α t).Valid ∧ WMMS (lemma3I2 α t) 0 = α * t ∧ WMMS (lemma3I2 α t) 1 = t := by
  have hαt : 0 < α * t := by nlinarith
  have hw1 : ∀ j, 0 < (lemma3I1 α t).w j := by
    intro j; fin_cases j <;> simp [lemma3I1] <;> nlinarith
  have hw2 : ∀ j, 0 < (lemma3I2 α t).w j := by
    intro j; fin_cases j <;> simp [lemma3I2] <;> nlinarith
  refine ⟨⟨hw1, ?_⟩, ?_, ?_, ⟨hw2, ?_⟩, ?_, ?_⟩
  · intro i e; fin_cases i <;> fin_cases e <;> simp [lemma3I1] <;> nlinarith
  · have := wmms_eq_w (lemma3I1 α t) hw1 0
      (by simp [lemma3I1, Instance.cost, Fin.sum_univ_three, Fin.sum_univ_two]; ring) ![0, 1, 1]
      (by intro j; fin_cases j <;>
            simp [lemma3I1, Instance.cost, bundle, Finset.sum_filter, Fin.sum_univ_three] <;>
            nlinarith)
    simpa [lemma3I1] using this
  · have := wmms_eq_w (lemma3I1 α t) hw1 1
      (by simp [lemma3I1, Instance.cost, Fin.sum_univ_three, Fin.sum_univ_two]; ring) ![0, 1, 0]
      (by intro j; fin_cases j <;>
            simp [lemma3I1, Instance.cost, bundle, Finset.sum_filter, Fin.sum_univ_three] <;>
            nlinarith)
    simpa [lemma3I1] using this
  · intro i e; fin_cases i <;> fin_cases e <;> simp [lemma3I2] <;> nlinarith
  · have := wmms_eq_w (lemma3I2 α t) hw2 0
      (by simp [lemma3I2, Instance.cost, Fin.sum_univ_three, Fin.sum_univ_two]) ![0, 0, 1]
      (by intro j; fin_cases j <;>
            simp [lemma3I2, Instance.cost, bundle, Finset.sum_filter, Fin.sum_univ_three] <;>
            nlinarith)
    simpa [lemma3I2] using this
  · have := wmms_eq_w (lemma3I2 α t) hw2 1
      (by simp [lemma3I2, Instance.cost, Fin.sum_univ_three, Fin.sum_univ_two]; ring) ![0, 1, 0]
      (by intro j; fin_cases j <;>
            simp [lemma3I2, Instance.cost, bundle, Finset.sum_filter, Fin.sum_univ_three] <;>
            nlinarith)
    simpa [lemma3I2] using this
