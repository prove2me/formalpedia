-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.assign_choice_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:18:23.384892+00:00
-- url     : https://prove2.me/submissions/2518e123-c2a4-45ab-85ba-0d849f5191a1

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_88.hex_af.Thm_MSTCuts2027_Parallel_triangle_cut_dichotomy

open MSTCuts2027.Parallel Prog

theorem solution : ∀ {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    (x w e : V) (C D : Finset V), IsSymmetricCutFunction F → x ≠ w → x ≠ e → w ≠ e →
    IsMincut F w e C → (x ∈ C ↔ w ∈ C) → IsMincut F x w D →
    (lam F w e ≤ lam F x w → IsMincut F x e C ∧ lam F x e = lam F w e) ∧
    (¬ lam F w e ≤ lam F x w → IsMincut F x e D ∧ lam F x e = lam F x w) := by
  intro V _ _ F x w e C D hF hxw hxe hwe hC hside hD
  have hdich := triangle_cut_dichotomy F hF w e x hxw hxe C hC hside
  -- triangle inequality: lam x w ≥ min (lam x e) (lam w e)
  have htri : min (lam F x e) (lam F w e) ≤ lam F x w := by
    rw [lam_eq_of_isMincut F hD]
    have hs := hD.1
    by_cases he : e ∈ D
    · -- D separates x,w; e on one side
      unfold Separates at hs
      rcases hs with ⟨hx, hw⟩ | ⟨hx, hw⟩
      · -- x ∈ D, w ∉ D, e ∈ D: separates w e
        exact (min_le_right _ _).trans (lam_le_of_separates F (Or.inr ⟨hw, he⟩))
      · exact (min_le_left _ _).trans (lam_le_of_separates F (Or.inr ⟨hx, he⟩))
    · unfold Separates at hs
      rcases hs with ⟨hx, hw⟩ | ⟨hx, hw⟩
      · exact (min_le_left _ _).trans (lam_le_of_separates F (Or.inl ⟨hx, he⟩))
      · exact (min_le_right _ _).trans (lam_le_of_separates F (Or.inl ⟨hw, he⟩))
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · rcases hdich with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩
    · exact ⟨h2, h1⟩
    · exfalso
      have hDe : IsMincut F x e D := (h2 D).2 hD
      have : lam F x e = lam F x w := by
        rw [lam_eq_of_isMincut F hDe, lam_eq_of_isMincut F hD]
      linarith
  · rcases hdich with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩
    · exfalso
      rw [h1, min_self] at htri
      exact hlt htri
    · have hDe : IsMincut F x e D := (h2 D).2 hD
      exact ⟨hDe, by rw [lam_eq_of_isMincut F hDe, lam_eq_of_isMincut F hD]⟩
