-- Prove2me | solution 1 for MultiSelectPandora.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:02:49.892678+00:00
-- url     : https://prove2.me/submissions/b1fde767-0d66-4f2e-87e9-d2330c00b042

import Mathlib
import Definitions.hex_eb.hex_96.Def_MultiSelectPandora_Inst
import Definitions.hex_b1.hex_85.Def_MultiSelectPandora_Inst_Valid
import Definitions.hex_d0.hex_da.Def_MultiSelectPandora_Inst_dp
import Definitions.hex_7d.hex_50.Def_MultiSelectPandora_IsSortedState
import Definitions.hex_85.hex_27.Def_MultiSelectPandora_DPData_value

section
namespace MultiSelectPandora.Dev.L37
open MultiSelectPandora

theorem stFloor_mono {k : ℕ} {a b : Fin k → ℝ} (h : ∀ j, a j ≤ b j) : stFloor a ≤ stFloor b := by
  unfold stFloor
  split_ifs with hk
  · exact h _
  · exact le_rfl

theorem insertTop_mono {k : ℕ} {a b : Fin k → ℝ} (h : ∀ j, a j ≤ b j) (x : ℝ) (j : Fin k) :
    insertTop a x j ≤ insertTop b x j := by
  unfold insertTop
  split_ifs with hj
  · exact max_le_max (h _) le_rfl
  · exact max_le_max (h _) (min_le_min le_rfl (h _))

theorem fold_mono {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (h : ∀ i ∈ s, g i ≤ f i) : s.fold max 0 g ≤ s.fold max 0 f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha]
    exact max_le_max (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem go_anti {n : ℕ} {s : Fin n → ℕ} (J : DPData n s) (hp : ∀ i j, 0 ≤ J.prob i j) {k : ℕ} :
    ∀ (m : ℕ) (U : Finset (Fin n)) (a b : Fin k → ℝ), (∀ j, a j ≤ b j) →
      DPData.value.go J m U b ≤ DPData.value.go J m U a := by
  intro m
  induction m with
  | zero => intro U a b h; simp [DPData.value.go]
  | succ m ih =>
    intro U a b h
    simp only [DPData.value.go]
    apply fold_mono
    intro i _
    have hf := stFloor_mono h
    apply max_le_max
    · apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hp i j)
      have h1 : J.openGain b i j ≤ J.openGain a i j := by
        unfold DPData.openGain
        have := max_le_max (sub_le_sub_left hf (J.w i j)) (le_refl (0:ℝ))
        linarith
      have h2 := ih (U.erase i) (insertTop a (J.x i j)) (insertTop b (J.x i j)) (insertTop_mono h _)
      linarith
    · have h1 : J.claimGain b i ≤ J.claimGain a i := by
        unfold DPData.claimGain
        exact max_le_max (sub_le_sub_left hf (J.b i)) (le_refl (0:ℝ))
      have h2 := ih (U.erase i) (insertTop a (J.b i)) (insertTop b (J.b i)) (insertTop_mono h _)
      linarith

end MultiSelectPandora.Dev.L37

namespace MultiSelectPandora

theorem chk_lemma_3_7 (I : Inst) (hI : I.Valid) (k : ℕ) (hk : 1 ≤ k) (α : Fin k → ℝ) (hα : IsSortedState α) :
    I.dp.value Finset.univ α ≤ I.dp.value Finset.univ (0 : Fin k → ℝ) := by
  unfold DPData.value
  exact Dev.L37.go_anti I.dp (fun i j => hI.2.2.1 i j) _ _ _ _ (fun j => hα.2 j)

end MultiSelectPandora
end
theorem solution : type_of% @MultiSelectPandora.chk_lemma_3_7 := @MultiSelectPandora.chk_lemma_3_7
