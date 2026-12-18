-- Prove2me | solution 1 for ScreeningTollsDamages.Gen.toll_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:00:44.613782+00:00
-- url     : https://prove2.me/submissions/fb2766a0-a3be-4abb-9c96-0aa098441f73

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory ScreeningTollsDamages ScreeningTollsDamages.Mechanism

namespace INFTF

theorem choice_A (cA cB : ℝ) (q : ℝ × ℝ) :
    tollChoice cA cB q = some Good.A ↔ (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) := by
  unfold tollChoice; split_ifs with h1 h2 <;> simp_all

theorem choice_B (cA cB : ℝ) (q : ℝ × ℝ) :
    tollChoice cA cB q = some Good.B ↔
      (¬ (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) ∧ (0 < q.2 - cB ∧ q.1 - cA < q.2 - cB)) := by
  unfold tollChoice; split_ifs with h1 h2 <;> simp_all

theorem util_eq (cA cB : ℝ) (p q : ℝ × ℝ) :
    (tollMech cA cB).util p q =
      if (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) then p.1 - cA
      else if (0 < q.2 - cB ∧ q.1 - cA < q.2 - cB) then p.2 - cB else 0 := by
  by_cases h1 : (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA)
  · have hc := (choice_A cA cB q).2 h1
    simp only [Mechanism.util, tollMech, hc, value, if_pos h1]; ring
  · by_cases h2 : (0 < q.2 - cB ∧ q.1 - cA < q.2 - cB)
    · have hc := (choice_B cA cB q).2 ⟨h1, h2⟩
      simp only [Mechanism.util, tollMech, hc, value, if_neg h1, if_pos h2]; ring
    · have hc : tollChoice cA cB q = none := by
        unfold tollChoice; rw [if_neg (by simpa using h1), if_neg (by simpa using h2)]
      simp only [Mechanism.util, tollMech, hc, if_neg h1, if_neg h2]

theorem util_self (cA cB : ℝ) (q : ℝ × ℝ) :
    (tollMech cA cB).util q q = max (max (q.1 - cA) 0) (max (q.2 - cB) 0) := by
  rw [util_eq]
  split_ifs with h1 h2
  · rw [max_eq_left (by rcases h1 with ⟨h1, h1'⟩; exact max_le (le_max_of_le_left h1') (le_trans
      (le_of_lt h1) (le_max_left _ _))), max_eq_left h1.1.le]
  · rcases h2 with ⟨h, h'⟩
    rw [max_eq_left h.le]; exact (max_eq_right (max_le h'.le h.le)).symm
  · push Not at h1 h2
    have ha : q.1 - cA ≤ 0 := by
      by_contra hc; push Not at hc
      have := h1 hc
      have := h2 (by linarith)
      linarith
    have hb : q.2 - cB ≤ 0 := by
      by_contra hc; push Not at hc
      have := h2 hc
      have := h1 (by linarith)
      linarith
    simp [max_eq_right ha, max_eq_right hb]

theorem hsA (cA cB : ℝ) : MeasurableSet {q : ℝ × ℝ | 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA} :=
  (measurableSet_lt measurable_const (measurable_fst.sub_const _)).inter
    (measurableSet_le (measurable_snd.sub_const _) (measurable_fst.sub_const _))

theorem hsB (cA cB : ℝ) : MeasurableSet {q : ℝ × ℝ | 0 < q.2 - cB ∧ q.1 - cA < q.2 - cB} :=
  (measurableSet_lt measurable_const (measurable_snd.sub_const _)).inter
    (measurableSet_lt (measurable_fst.sub_const _) (measurable_snd.sub_const _))

end INFTF

open INFTF in
theorem solution {L : ℝ} (μ : Measure (ℝ × ℝ)) (sA sB cA cB : ℝ)
    (hmc : IsMarketClearing (typeSquare L) μ sA sB cA cB) :
    (tollMech cA cB).Feasible (typeSquare L) μ sA sB ∧
    ∀ q : ℝ × ℝ, (tollMech cA cB).util q q = max (max (q.1 - cA) 0) (max (q.2 - cB) 0) := by
  obtain ⟨hcA, hcB, hmA, hmB⟩ := hmc
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hmA.le, hmB.le⟩, util_self cA cB⟩
  · intro q _
    refine ⟨?_, by simp [tollMech], by simp [tollMech]⟩
    simp only [tollMech]
    split <;> simp_all
  · have : (tollMech cA cB).toll = fun q =>
        if (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) then cA
        else if (0 < q.2 - cB ∧ q.1 - cA < q.2 - cB) then cB else 0 := by
      funext q; simp only [tollMech, tollChoice]; split_ifs <;> rfl
    rw [this]
    exact Measurable.ite (hsA cA cB) measurable_const (Measurable.ite (hsB cA cB) measurable_const measurable_const)
  · simp only [tollMech]; exact measurable_const
  · have : {q : ℝ × ℝ | (tollMech cA cB).good q = some Good.A} =
        {q | 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA} := by
      ext q; simp only [tollMech, Set.mem_setOf_eq, Set.mem_inter_iff]; exact choice_A cA cB q
    rw [this]
    exact hsA cA cB
  · have : {q : ℝ × ℝ | (tollMech cA cB).good q = some Good.B} =
        {q : ℝ × ℝ | 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA}ᶜ ∩
          {q | 0 < q.2 - cB ∧ q.1 - cA < q.2 - cB} := by
      ext q; simp only [tollMech, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      exact choice_B cA cB q
    rw [this]
    exact (hsA cA cB).compl.inter (hsB cA cB)
  · intro p _ q _
    rw [util_self, util_eq]
    split_ifs
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · intro p _
    rw [util_self]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
