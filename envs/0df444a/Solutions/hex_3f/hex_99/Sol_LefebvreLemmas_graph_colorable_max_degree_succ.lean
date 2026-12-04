-- Prove2me | solution 1 for LefebvreLemmas.graph_colorable_max_degree_succ
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:09:48.076634+00:00
-- url     : https://prove2.me/submissions/ca43ace4-54a7-47f5-9f11-aea24a3ec701

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.Colorable (G.maxDegree + 1) := by
  classical
  let K := Fin (G.maxDegree + 1)
  have aux (s : Finset V) : ∃ f : V → K, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → f u ≠ f v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨f, hf⟩ := ih
      have hb : ((G.neighborFinset a).image f).card < (Finset.univ : Finset K).card := by
        have hi := Finset.card_image_le (s := G.neighborFinset a) (f := f)
        have hd := G.degree_le_maxDegree a
        simpa [K, SimpleGraph.degree] using (lt_of_le_of_lt hi (Nat.lt_succ_of_le hd))
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
      have hnew (w : V) (hw : G.Adj a w) : c ≠ f w := by
        rintro rfl
        exact hc (Finset.mem_image_of_mem f ((G.mem_neighborFinset _ _).mpr hw))
      refine ⟨fun v => if v = a then c else f v, ?_⟩
      intro u hu v hv huv
      by_cases h₁ : u = a
      · subst u
        simpa [huv.ne.symm] using hnew v huv
      by_cases h₂ : v = a
      · subst v
        simpa [h₁] using (hnew u huv.symm).symm
      simpa [h₁, h₂] using hf u ((Finset.mem_insert.mp hu).resolve_left h₁) v ((Finset.mem_insert.mp hv).resolve_left h₂) huv
  obtain ⟨f, hf⟩ := aux Finset.univ
  exact ⟨SimpleGraph.Coloring.mk f (fun {u v} huv => hf u (Finset.mem_univ _) v (Finset.mem_univ _) huv)⟩
