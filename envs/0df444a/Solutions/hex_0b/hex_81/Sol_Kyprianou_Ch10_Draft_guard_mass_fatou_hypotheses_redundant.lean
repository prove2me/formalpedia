-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_mass_fatou_hypotheses_redundant
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T07:08:21.704397+00:00
-- url     : https://prove2.me/submissions/219a2bd1-8ec3-40a1-b369-10c78562e53d

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (s : Set Kyprianou.Ch10.Mass) (a : Kyprianou.Ch10.Mass),
      (a ∈ s → sInf s ≤ a) ∧ ((∀ b ∈ s, a ≤ b) → a ≤ sInf s) := by
  intro s a
  refine ⟨?_, ?_⟩
  · intro ha
    exact csInf_le (OrderBot.bddBelow s) ha
  · intro ha
    by_cases hne : s.Nonempty
    · exact le_csInf hne ha
    · have hEmpty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hEmpty
      have htop : sInf (∅ : Set Kyprianou.Ch10.Mass) = ⊤ := WithTop.sInf_empty
      rw [htop]
      exact le_top
