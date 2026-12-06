-- Prove2me | Definitions.hex_e4.hex_22.Def_Tile_Negative_ConstraintGraph
-- name    : Tile_Negative_ConstraintGraph
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:04:11.21844+00:00
-- url     : https://prove2.me/theorems/e42209b9-4fc5-44ad-bd14-a24bcf64853d
-- title:
--   Tile.Negative.ConstraintGraph
-- statement:
--   Component-constant separator constraints.
--
--   Definition layer of module `Tile.Negative.ConstraintGraph` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ConstraintGraph.lean

import Definitions.hex_d7.hex_3e.Def_Tile_Geometry_Reachability_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation

namespace Tile

namespace Negative

namespace ConstraintGraph

/-- A Boolean labeling is constant across every edge of a relation. -/
def EdgeConstant {α : Type*} (edge : α → α → Prop)
    (color : α → Bool) : Prop :=
  ∀ ⦃x y⦄, edge x y → color x = color y

/-- Forced-left vertices receive `false` and forced-right vertices receive
`true`. The names are conventional; globally complementing a certificate
preserves all geometric content. -/
def RespectsForcing {α : Type*} (left right : Set α)
    (color : α → Bool) : Prop :=
  (∀ ⦃x⦄, x ∈ left → color x = false) ∧
    ∀ ⦃x⦄, x ∈ right → color x = true

/-- No relation component contains both a forced-left and forced-right
vertex. Reflexive reachability makes overlap of the two forced sets an
immediate conflict. -/
def Consistent {α : Type*} (edge : α → α → Prop)
    (left right : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ left → ∀ ⦃y⦄, y ∈ right →
    ¬Relation.ReflTransGen edge x y

theorem EdgeConstant.reflTransGen {α : Type*} {edge : α → α → Prop}
    {color : α → Bool} (hconstant : EdgeConstant edge color)
    {x y : α} (hpath : Relation.ReflTransGen edge x y) :
    color x = color y := by
  induction hpath with
  | refl => rfl
  | tail hprefix hlast ih => exact ih.trans (hconstant hlast)

/-- Every separator certificate rules out a forced-label conflict. -/
theorem consistent_of_certificate {α : Type*} {edge : α → α → Prop}
    {left right : Set α} {color : α → Bool}
    (hconstant : EdgeConstant edge color)
    (hforcing : RespectsForcing left right color) :
    Consistent edge left right := by
  intro x hx y hy hpath
  have heq := hconstant.reflTransGen hpath
  rw [hforcing.1 hx, hforcing.2 hy] at heq
  contradiction

/-- Reachability from the right-forced set supplies a canonical separator
when no component is forced on both sides. The definition is noncomputable
only because the theorem is stated for arbitrary relations and sets; finite
instances may replace it with a verified search procedure. -/
noncomputable def componentColor {α : Type*} (edge : α → α → Prop)
    (right : Set α) (x : α) : Bool := by
  classical
  exact if ∃ source ∈ right, Relation.ReflTransGen edge source x
    then true else false

theorem componentColor_eq_true {α : Type*} {edge : α → α → Prop}
    {right : Set α} {x : α}
    (hx : ∃ source ∈ right, Relation.ReflTransGen edge source x) :
    componentColor edge right x = true := by
  classical
  simp [componentColor, hx]

theorem componentColor_eq_false {α : Type*} {edge : α → α → Prop}
    {right : Set α} {x : α}
    (hx : ¬∃ source ∈ right, Relation.ReflTransGen edge source x) :
    componentColor edge right x = false := by
  classical
  simp [componentColor, hx]

/-- For a symmetric relation, the canonical reachability coloring is constant
on every edge. -/
theorem componentColor_edgeConstant {α : Type*} {edge : α → α → Prop}
    (hsymm : ∀ ⦃x y⦄, edge x y → edge y x) (right : Set α) :
    EdgeConstant edge (componentColor edge right) := by
  intro x y hxy
  classical
  by_cases hx : ∃ source ∈ right, Relation.ReflTransGen edge source x
  · have hy : ∃ source ∈ right, Relation.ReflTransGen edge source y := by
      rcases hx with ⟨source, hsource, hpath⟩
      exact ⟨source, hsource, hpath.tail hxy⟩
    rw [componentColor_eq_true hx, componentColor_eq_true hy]
  · have hy : ¬∃ source ∈ right, Relation.ReflTransGen edge source y := by
      rintro ⟨source, hsource, hpath⟩
      exact hx ⟨source, hsource, hpath.tail (hsymm hxy)⟩
    rw [componentColor_eq_false hx, componentColor_eq_false hy]

/-- The canonical coloring assigns `true` to every right-forced vertex. -/
theorem componentColor_right {α : Type*} (edge : α → α → Prop)
    (right : Set α) {x : α} (hx : x ∈ right) :
    componentColor edge right x = true := by
  apply componentColor_eq_true
  exact ⟨x, hx, Relation.ReflTransGen.refl⟩

/-- Under consistency and symmetry, the canonical coloring assigns `false`
to every left-forced vertex. -/
theorem componentColor_left {α : Type*} {edge : α → α → Prop}
    (hsymm : ∀ ⦃x y⦄, edge x y → edge y x)
    {left right : Set α} (hconsistent : Consistent edge left right)
    {x : α} (hx : x ∈ left) :
    componentColor edge right x = false := by
  apply componentColor_eq_false
  rintro ⟨source, hsource, hpath⟩
  exact hconsistent hx hsource
    (Geometry.reflTransGen_symm_of_symm hsymm hpath)

/-- A component-constant Boolean separator exists exactly when the forced
labels are component-compatible. -/
theorem exists_certificate_iff {α : Type*} {edge : α → α → Prop}
    (hsymm : ∀ ⦃x y⦄, edge x y → edge y x)
    (left right : Set α) :
    (∃ color : α → Bool,
      EdgeConstant edge color ∧ RespectsForcing left right color) ↔
      Consistent edge left right := by
  constructor
  · rintro ⟨color, hconstant, hforcing⟩
    exact consistent_of_certificate hconstant hforcing
  · intro hconsistent
    refine ⟨componentColor edge right,
      componentColor_edgeConstant hsymm right, ?_⟩
    exact ⟨fun _ hx => componentColor_left hsymm hconsistent hx,
      fun _ hx => componentColor_right edge right hx⟩

end ConstraintGraph

end Negative

end Tile


