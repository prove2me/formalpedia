-- Prove2me | solution 1 for MetricTSPSublinear.forest_induced_edges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:08:49.697294+00:00
-- url     : https://prove2.me/submissions/7fb0b3f4-1e55-4156-b979-7c0559e5326c

import Mathlib

open SimpleGraph Finset

theorem solution {V : Type} [Fintype V] [DecidableEq V] (R : SimpleGraph V) [DecidableRel R.Adj]
    (hR : R.IsAcyclic) (A : Finset V) (hA : A.Nonempty) :
    (R.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)).card + 1 ≤ A.card := by
  classical
  obtain ⟨x0, hx0⟩ := hA
  set H := R.induce (A : Set V) with hH
  have hHa : H.IsAcyclic := hR.induce _
  have : Nonempty (A : Set V) := ⟨⟨x0, hx0⟩⟩
  obtain ⟨T, hHT, -, hT⟩ := (connected_top (V := (A : Set V))).exists_isTree_le_of_le_of_isAcyclic le_top hHa
  have hcT := hT.card_edgeFinset
  have hcard : Fintype.card (A : Set V) = A.card := by simp
  rw [hcard] at hcT
  rw [← hcT, add_le_add_iff_right]
  -- the filtered edges are the images of tree edges
  calc (R.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)).card
      ≤ (T.edgeFinset.image (Sym2.map Subtype.val)).card := by
        apply card_le_card
        intro e he
        rw [mem_filter, mem_edgeFinset] at he
        obtain ⟨heR, heA⟩ := he
        induction e using Sym2.ind with
        | h u v =>
          have hu : u ∈ A := heA u (Sym2.mem_mk_left u v)
          have hv : v ∈ A := heA v (Sym2.mem_mk_right u v)
          rw [mem_image]
          refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
          rw [mem_edgeFinset, mem_edgeSet]
          apply hHT
          simp only [hH, comap_adj, Function.Embedding.subtype_apply]
          exact heR
    _ ≤ T.edgeFinset.card := card_image_le
