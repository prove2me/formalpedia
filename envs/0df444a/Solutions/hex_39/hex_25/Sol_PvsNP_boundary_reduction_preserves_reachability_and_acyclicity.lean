-- Prove2me | solution 1 for PvsNP.boundary_reduction_preserves_reachability_and_acyclicity
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T23:12:21.017594+00:00
-- url     : https://prove2.me/submissions/0b5ca434-c0c0-43e5-b00f-ee1eed46c46a

import Mathlib

set_option autoImplicit false

namespace PvsNP.CrossingTraceAcyclicity

open Relation

/-- Positive internal paths are reduced to edges between retained vertices.
Seam edges already have both endpoints retained. -/
def boundaryEdge {Visit : Type} (keep : Visit → Prop)
    (inside seam : Visit → Visit → Prop) (a b : Visit) : Prop :=
  (keep a ∧ keep b ∧ TransGen inside a b) ∨ seam a b

theorem boundary_reach_iff {Visit : Type} (keep : Visit → Prop)
    (inside seam : Visit → Visit → Prop)
    (seamKept : ∀ {a b}, seam a b → keep a ∧ keep b)
    {a b : Visit} (ha : keep a) (hb : keep b) :
    TransGen (boundaryEdge keep inside seam) a b ↔ TransGen (fun x y => inside x y ∨ seam x y) a b := by
  constructor
  · intro short
    clear ha hb
    induction short with
    | single edge =>
      rcases edge with internal | cross
      · exact TransGen.mono (fun _ _ h => Or.inl h) _ _ internal.2.2
      · exact .single (Or.inr cross)
    | tail _ edge ih =>
      rcases edge with internal | cross
      · exact ih.trans (TransGen.mono (fun _ _ h => Or.inl h) _ _ internal.2.2)
      · exact ih.tail (Or.inr cross)
  · intro full
    let S := boundaryEdge keep inside seam
    suffices ∃ z, keep z ∧ ReflTransGen S a z ∧ ReflTransGen inside z b ∧
        (TransGen S a z ∨ TransGen inside z b) by
      obtain ⟨z, hz, lead, suffix, nonempty⟩ := this
      rcases reflTransGen_iff_eq_or_transGen.mp suffix with same | positive
      · subst b
        rcases nonempty with path | cycle
        · exact path
        · exact .tail' lead (Or.inl ⟨hz, hz, cycle⟩)
      · exact .tail' lead (Or.inl ⟨hz, hb, positive⟩)
    clear hb
    induction full with
    | single edge =>
      rcases edge with internal | cross
      · exact ⟨a, ha, .refl, .single internal, Or.inr (.single internal)⟩
      · have reduced : S a _ := Or.inr cross
        exact ⟨_, (seamKept cross).2, .single reduced, .refl, Or.inl (.single reduced)⟩
    | @tail y b _ edge ih =>
      obtain ⟨z, hz, lead, suffix, positive⟩ := ih
      rcases edge with internal | cross
      · exact ⟨z, hz, lead, suffix.tail internal,
          positive.imp id (fun p => p.tail internal)⟩
      · obtain ⟨hy, hb⟩ := seamKept cross
        have leadToY : ReflTransGen S a y := by
          rcases reflTransGen_iff_eq_or_transGen.mp suffix with same | path
          · subst y
            exact lead
          · exact lead.tail (Or.inl ⟨hz, hy, path⟩)
        exact ⟨b, hb, leadToY.tail (Or.inr cross), .refl,
          Or.inl (.tail' leadToY (Or.inr cross))⟩

private theorem internal_or_seam {Visit : Type} (inside seam : Visit → Visit → Prop)
    {a b : Visit} (full : TransGen (fun x y => inside x y ∨ seam x y) a b) :
    TransGen inside a b ∨ ∃ x y, seam x y ∧
      ReflTransGen (fun x y => inside x y ∨ seam x y) a x ∧
      ReflTransGen (fun x y => inside x y ∨ seam x y) y b := by
  induction full with
  | single edge =>
    rcases edge with internal | cross
    · exact Or.inl (.single internal)
    · exact Or.inr ⟨_, _, cross, .refl, .refl⟩
  | @tail y b _ edge ih =>
    rcases ih with internal | marked
    · rcases edge with nextInside | cross
      · exact Or.inl (internal.tail nextInside)
      · exact Or.inr ⟨y, b, cross, (TransGen.mono (fun _ _ h => Or.inl h) _ _ internal).to_reflTransGen,
          .refl⟩
    · obtain ⟨u, v, crossed, lead, suffix⟩ := marked
      exact Or.inr ⟨u, v, crossed, lead, suffix.tail edge⟩

/-- Hidden cycles are checked inside a child; every cycle using a seam is
visible after keeping positive reachability among the boundary vertices. -/
theorem boundary_acyclic_iff {Visit : Type} (keep : Visit → Prop)
    (inside seam : Visit → Visit → Prop)
    (seamKept : ∀ {a b}, seam a b → keep a ∧ keep b) :
    (∀ v, ¬ TransGen (fun x y => inside x y ∨ seam x y) v v) ↔
      (∀ v, ¬ TransGen inside v v) ∧
      (∀ v, keep v → ¬ TransGen (boundaryEdge keep inside seam) v v) := by
  constructor
  · intro none
    refine ⟨fun v loop => none v (TransGen.mono (fun _ _ h => Or.inl h) _ _ loop), ?_⟩
    exact fun v hv loop => none v ((boundary_reach_iff keep inside seam seamKept hv hv).mp loop)
  · rintro ⟨insideNone, seamNone⟩ v loop
    rcases internal_or_seam inside seam loop with internal | marked
    · exact insideNone v internal
    · obtain ⟨a, b, hseam, lead, suffix⟩ := marked
      have ha := (seamKept hseam).1
      have rotated : TransGen (fun x y => inside x y ∨ seam x y) a a :=
        .head' (Or.inr hseam) (suffix.trans lead)
      exact seamNone a ha ((boundary_reach_iff keep inside seam seamKept ha ha).mpr rotated)

end PvsNP.CrossingTraceAcyclicity

theorem solution {Vertex : Type}
    (keep : Vertex → Prop) (inside seam : Vertex → Vertex → Prop)
    (seamKept : ∀ {a b}, seam a b → keep a ∧ keep b) :
    let full := fun a b => inside a b ∨ seam a b
    let reduced := fun a b =>
      (keep a ∧ keep b ∧ Relation.TransGen inside a b) ∨ seam a b
    (∀ a b, keep a → keep b →
      (Relation.TransGen reduced a b ↔ Relation.TransGen full a b)) ∧
    ((∀ v, ¬ Relation.TransGen full v v) ↔
      (∀ v, ¬ Relation.TransGen inside v v) ∧
      (∀ v, keep v → ¬ Relation.TransGen reduced v v)) := by
  exact ⟨fun _ _ ha hb => PvsNP.CrossingTraceAcyclicity.boundary_reach_iff keep inside seam seamKept ha hb,
    PvsNP.CrossingTraceAcyclicity.boundary_acyclic_iff keep inside seam seamKept⟩
