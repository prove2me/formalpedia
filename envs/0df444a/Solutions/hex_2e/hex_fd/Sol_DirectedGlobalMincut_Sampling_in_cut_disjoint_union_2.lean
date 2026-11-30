-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.in_cut_disjoint_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:18:36.991849+00:00
-- url     : https://prove2.me/submissions/edd9f175-6709-438f-8de6-f88bde0d28f0

import Mathlib
import Theorems.hex_e8.hex_b8.Thm_DirectedGlobalMincut_Sampling_in_cut_submodular_identity

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (A B : Finset (Fin n))
    (hAB : Disjoint A B) :
    cutWeight G w (A ∪ B) +
      ∑ e ∈ G.arcs.filter (fun e => (G.tail e ∈ A ∧ G.head e ∈ B) ∨
        (G.tail e ∈ B ∧ G.head e ∈ A)), w e =
      cutWeight G w A + cutWeight G w B := by
  have h := in_cut_submodular_identity G w A B
  have hI : A ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.1 hAB
  have h0 : cutWeight G w ∅ = 0 := by
    unfold cutWeight; simp [Digraph.enteringArcs]
  have hA : A \ B = A := Finset.sdiff_eq_self_of_disjoint hAB
  have hB : B \ A = B := Finset.sdiff_eq_self_of_disjoint hAB.symm
  rw [hI, h0, hA, hB] at h
  linarith
