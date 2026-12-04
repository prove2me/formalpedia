-- Prove2me | solution 1 for LefebvreLemmas.graph_edges_add_edges_compl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:57:49.932205+00:00
-- url     : https://prove2.me/submissions/bab801d4-c60e-4230-8e6f-6153c75e70d2

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have hd : Disjoint G.edgeFinset Gᶜ.edgeFinset := SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
  have he : (G ⊔ Gᶜ).edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
    SimpleGraph.edgeFinset_inj.mpr sup_compl_eq_top
  rw [← Finset.card_union_of_disjoint hd, ← SimpleGraph.edgeFinset_sup, he,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
