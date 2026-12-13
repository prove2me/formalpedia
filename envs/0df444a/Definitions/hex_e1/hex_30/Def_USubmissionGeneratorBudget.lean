-- Prove2me | Definitions.hex_e1.hex_30.Def_USubmissionGeneratorBudget
-- name    : USubmissionGeneratorBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T13:23:51.009247+00:00
-- url     : https://prove2.me/theorems/e1308f8e-fa2d-5789-8992-c7ebc28792a0
-- title:
--   U module Submission.GeneratorBudget
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_ec.hex_32.Def_USubmissionNormalizedGrid

/-! The coefficient field starts with the anchor **positions** already adjoined.
The tuples below contain only additional generators. -/

namespace GridRefinement

universe u
variable {F : Type u} [Field F]
variable {n m : ℕ} {B : Subfield F} (G : VelocityGrid F n m)

def HoldsAnchorData (K : Subfield F) : Prop :=
  ∀ j, (G.U j).1 ∈ K ∧ (G.U j).2 ∈ K ∧ G.T j ∈ K

abbrev Generated (B : Subfield F) {q : ℕ} (g : Fin q → F) :=
  IntermediateField.adjoin B (Set.range g)

lemma gen_mem {q : ℕ} (g : Fin q → F) (j : Fin q) : g j ∈ Generated B g :=
  IntermediateField.subset_adjoin B _ ⟨j, rfl⟩

lemma base_mem {q : ℕ} (g : Fin q → F) {x : F} (hx : x ∈ B) : x ∈ Generated B g :=
  (Generated B g).algebraMap_mem ⟨x, hx⟩

lemma parallel_mem {K : Subfield F} {v W : F × F} {s : F} (hs : s ∈ K)
    (hv : v.1 ∈ K ∧ v.2 ∈ K) (hW : W = s • v) : W.1 ∈ K ∧ W.2 ∈ K := by
  subst W
  exact ⟨K.mul_mem hs hv.1, K.mul_mem hs hv.2⟩

theorem general_anchor_generators (G : VelocityGrid F n 4)
    (hr : ∀ j, (G.r j).1 ∈ B ∧ (G.r j).2 ∈ B)
    (hT : G.T 0 = 0) (hU : G.U 0 = 0)
    (h2 : G.U 1 = 0 ∨ G.U 1 = G.r 1 - G.r 0) :
    ∃ g : Fin 7 → F, HoldsAnchorData G (Generated B g).toSubfield := by
  let g : Fin 7 → F := ![(G.U 2).1, (G.U 2).2, (G.U 3).1, (G.U 3).2, G.T 1, G.T 2, G.T 3]
  refine ⟨g, ?_⟩
  let K := (Generated B g).toSubfield
  change HoldsAnchorData G K
  have hg (i : Fin 7) : g i ∈ K := gen_mem g i
  have hb {x : F} (hx : x ∈ B) : x ∈ K := base_mem g hx
  intro j
  fin_cases j
  · change (G.U 0).1 ∈ K ∧ (G.U 0).2 ∈ K ∧ G.T 0 ∈ K
    rw [hT, hU]
    exact ⟨K.zero_mem, K.zero_mem, K.zero_mem⟩
  · change (G.U 1).1 ∈ K ∧ (G.U 1).2 ∈ K ∧ G.T 1 ∈ K
    refine ⟨?_, ?_, hg 4⟩
    · rcases h2 with h | h
      · rw [h]; exact K.zero_mem
      · rw [h]; exact K.sub_mem (hb (hr 1).1) (hb (hr 0).1)
    · rcases h2 with h | h
      · rw [h]; exact K.zero_mem
      · rw [h]; exact K.sub_mem (hb (hr 1).2) (hb (hr 0).2)
  · exact ⟨hg 0, hg 1, hg 5⟩
  · exact ⟨hg 2, hg 3, hg 6⟩

theorem line_anchor_generators_four (G : VelocityGrid F n 4) (v : F × F)
    (hv : v.1 ∈ B ∧ v.2 ∈ B) (s : Fin 4 → F) (hs : ∀ j, G.U j = s j • v)
    (hT : G.T 0 = 0) (h0 : s 0 = 0) (h1 : s 1 = 0 ∨ s 1 = 1) :
    ∃ g : Fin 5 → F, HoldsAnchorData G (Generated B g).toSubfield := by
  let g : Fin 5 → F := ![s 2, s 3, G.T 1, G.T 2, G.T 3]
  let K := (Generated B g).toSubfield
  refine ⟨g, ?_⟩
  change HoldsAnchorData G K
  have hg (i : Fin 5) : g i ∈ K := gen_mem g i
  have hV : v.1 ∈ K ∧ v.2 ∈ K := ⟨base_mem g hv.1, base_mem g hv.2⟩
  have hS (i : Fin 4) : s i ∈ K := by
    fin_cases i
    · change s 0 ∈ K
      rw [h0]
      exact K.zero_mem
    · change s 1 ∈ K
      rcases h1 with h | h
      · rw [h]; exact K.zero_mem
      · rw [h]; exact K.one_mem
    · exact hg 0
    · exact hg 1
  have ht (i : Fin 4) : G.T i ∈ K := by
    fin_cases i
    · change G.T 0 ∈ K
      rw [hT]
      exact K.zero_mem
    · exact hg 2
    · exact hg 3
    · exact hg 4
  exact fun i => ⟨(parallel_mem (hS i) hV (hs i)).1, (parallel_mem (hS i) hV (hs i)).2, ht i⟩

theorem line_anchor_generators_three (G : VelocityGrid F n 3) (v : F × F)
    (hv : v.1 ∈ B ∧ v.2 ∈ B) (s : Fin 3 → F) (hs : ∀ j, G.U j = s j • v)
    (hT : G.T 0 = 0) (h0 : s 0 = 0) (h1 : s 1 = 0 ∨ s 1 = 1) :
    ∃ g : Fin 3 → F, HoldsAnchorData G (Generated B g).toSubfield := by
  let g : Fin 3 → F := ![s 2, G.T 1, G.T 2]
  let K := (Generated B g).toSubfield
  refine ⟨g, ?_⟩
  change HoldsAnchorData G K
  have hg (i : Fin 3) : g i ∈ K := gen_mem g i
  have hV : v.1 ∈ K ∧ v.2 ∈ K := ⟨base_mem g hv.1, base_mem g hv.2⟩
  have hS (i : Fin 3) : s i ∈ K := by
    fin_cases i
    · change s 0 ∈ K
      rw [h0]
      exact K.zero_mem
    · change s 1 ∈ K
      rcases h1 with h | h
      · rw [h]; exact K.zero_mem
      · rw [h]; exact K.one_mem
    · exact hg 0
  have ht (i : Fin 3) : G.T i ∈ K := by
    fin_cases i
    · change G.T 0 ∈ K
      rw [hT]
      exact K.zero_mem
    · exact hg 1
    · exact hg 2
  exact fun i => ⟨(parallel_mem (hS i) hV (hs i)).1, (parallel_mem (hS i) hV (hs i)).2, ht i⟩

end GridRefinement


