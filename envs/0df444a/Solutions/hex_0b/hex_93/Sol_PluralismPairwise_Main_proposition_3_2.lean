-- Prove2me | solution 1 for PluralismPairwise.Main.proposition_3_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T16:47:33.99574+00:00
-- url     : https://prove2.me/submissions/7e3ac0a3-2e8d-4b7d-8c63-bac7089aece7

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

open PluralismPairwise.Main

namespace P0Plur

def σ (F : BinaryRule) : BinaryRule := fun i => 1 - F i

lemma σσ (F : BinaryRule) : σ (σ F) = F := by
  funext i; simp only [σ]; generalize F i = a; fin_cases a <;> rfl

lemma generic (g : BinaryRule → ℝ) (hpm : ∀ F, g F = 1 ∨ g F = -1)
    (hσ : ∀ F, g (σ F) = - g F) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ A : Set BinaryRule,
      Nonempty (A ≃ {F // F ∉ A}) ∧ (∀ F ∈ A, g F = delta) ∧ (∀ F ∉ A, g F = -delta) := by
  refine ⟨1, one_pos, {F | g F = 1}, ⟨?_⟩, fun F h => h, fun F h => ?_⟩
  · refine
      { toFun := fun F => ⟨σ F.1, by
          show ¬ g (σ F.1) = 1
          rw [hσ, F.2]; norm_num⟩
        invFun := fun G => ⟨σ G.1, by
          show g (σ G.1) = 1
          rw [hσ]
          rcases hpm G.1 with h | h
          · exact absurd h G.2
          · rw [h]; norm_num⟩
        left_inv := fun F => Subtype.ext (σσ F.1)
        right_inv := fun G => Subtype.ext (σσ G.1) }
  · rcases hpm F with h' | h'
    · exact absurd h' h
    · exact h'

lemma allF (P : BinaryRule → Prop) (h : ∀ a b : Fin 2, P ![a, b]) : ∀ F, P F := by
  intro F
  have e : F = ![F 0, F 1] := by funext i; fin_cases i <;> rfl
  rw [e]; exact h _ _

end P0Plur

open P0Plur in
theorem solution :
    egalitarian2 Fab = 1 ∧ egalitarian2 Fba = 1 ∧
    egalitarian2 Faa = 0 ∧ egalitarian2 Fbb = 0 ∧
    PerfectlyInseparablePriority (onePriorityModel egalitarian2) 0 := by
  refine ⟨by norm_num [egalitarian2, shareA, Fab], by norm_num [egalitarian2, shareA, Fba],
    by norm_num [egalitarian2, shareA, Faa], by norm_num [egalitarian2, shareA, Fbb], ?_⟩
  rintro ⟨x, y, y'⟩ hq
  simp only at hq
  apply generic
  · apply allF
    intro a b
    fin_cases x <;> fin_cases y <;> fin_cases y' <;> simp at hq <;> fin_cases a <;> fin_cases b <;>
      norm_num [gap, project, onePriorityModel, egalitarian2, shareA, Function.update, σ]
  · apply allF
    intro a b
    fin_cases x <;> fin_cases y <;> fin_cases y' <;> simp at hq <;> fin_cases a <;> fin_cases b <;>
      norm_num [gap, project, onePriorityModel, egalitarian2, shareA, Function.update, σ]
