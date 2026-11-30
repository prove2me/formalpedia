-- Prove2me | solution 1 for WilliamsonShmoys.disconnected_planar_drawing_has_strict_planar_supergraph__p2m_c35528ef_9e7a_47ce_ad15_6f32623d8cca_a1
-- status  : ACCEPTED   (disprove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T16:00:23.745054+00:00
-- url     : https://prove2.me/submissions/5e55fc79-921b-4257-85ad-8708f7fde938

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn


set_option autoImplicit false
theorem _root_.solution : ¬ (∀ {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hdis : ¬ M.Connected), ∃ N : SimpleGraph V,
      M ≤ N ∧ WilliamsonShmoys.HasPlanarDrawingOn N ∧ N ≠ M) := by
  intro h
  let G : SimpleGraph (Fin 0) := ⊥
  have hG : WilliamsonShmoys.HasPlanarDrawingOn G := by
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  have hn : ¬ G.Connected := by
    intro hc
    obtain ⟨v⟩ := hc.nonempty
    exact Fin.elim0 v
  obtain ⟨N, _, _, hn⟩ := @h (Fin 0) inferInstance inferInstance G hG hn
  apply hn
  ext u v
  exact Fin.elim0 u

