-- Prove2me | Definitions.hex_37.hex_73.Def_Tile_Checker_FiniteSeedCertificate
-- name    : Tile_Checker_FiniteSeedCertificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:15:14.860659+00:00
-- url     : https://prove2.me/theorems/3773c34f-a1f1-4419-9c2b-f8b548831eae
-- title:
--   Tile.Checker.FiniteSeedCertificate
-- statement:
--   Reflected certificates for finite physical seeds.
--
--   Definition layer of module `Tile.Checker.FiniteSeedCertificate` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/FiniteSeedCertificate.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_7d.hex_28.Def_Tile_ATAM_Connectivity
import Definitions.hex_55.hex_2a.Def_Tile_ATAM_Binding_part2
import Definitions.hex_d7.hex_3e.Def_Tile_Geometry_Reachability_part2
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace Checker

namespace FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

abbrev PhysicalTile (d : ℕ) (Label : Type*) :=
  TileType d (GluePort Label)

/-- One finite compiler claim about a physical seed cell. -/
structure SeedCell (d : ℕ) (Label : Type*) where
  position : Geometry.Position d
  tile : PhysicalTile d Label
  deriving DecidableEq

abbrev Manifest (d : ℕ) (Label : Type*) := List (SeedCell d Label)

namespace Manifest

/-- Materialize a manifest as a raw configuration.  Later list entries are
placed first; value consistency makes duplicate claims order-independent. -/
def raw : Manifest d Label → RawAssembly d (GluePort Label)
  | [] => Configuration.empty
  | cell :: rest => (raw rest).place cell.position cell.tile

/-- The distinct coordinates named by the manifest. -/
def supportFinset (manifest : Manifest d Label) :
    Finset (Geometry.Position d) :=
  (manifest.map SeedCell.position).toFinset

omit [DecidableEq Label] in
theorem support_raw (manifest : Manifest d Label) :
    manifest.raw.support =
      (manifest.supportFinset : Set (Geometry.Position d)) := by
  induction manifest with
  | nil => simp [raw, supportFinset, Configuration.empty,
      Configuration.support]
  | cons cell rest ih =>
      rw [raw, Configuration.support_place, ih]
      ext position
      simp [supportFinset]

omit [DecidableEq Label] in
theorem finite_support (manifest : Manifest d Label) :
    manifest.raw.support.Finite := by
  rw [support_raw]
  exact Finset.finite_toSet manifest.supportFinset

/-- Repeated coordinate claims agree as extensional physical tiles. -/
def ValueConsistent (manifest : Manifest d Label) : Prop :=
  ∀ ⦃first⦄, first ∈ manifest → ∀ ⦃second⦄, second ∈ manifest →
    first.position = second.position → first.tile = second.tile

/-- Quadratic reflected consistency check.  Compiler manifests are small
enough that keeping this simple table is preferable to adding a map invariant. -/
def valueConsistentB (manifest : Manifest d Label) : Bool :=
  manifest.all fun first => manifest.all fun second =>
    decide (first.position ≠ second.position ∨ first.tile = second.tile)

theorem valueConsistentB_eq_true_iff (manifest : Manifest d Label) :
    manifest.valueConsistentB = true ↔ manifest.ValueConsistent := by
  simp only [valueConsistentB, List.all_eq_true, decide_eq_true_eq,
    ValueConsistent]
  constructor
  · intro h first hfirst second hsecond hposition
    rcases h first hfirst second hsecond with hne | heq
    · exact (hne hposition).elim
    · exact heq
  · intro h first hfirst second hsecond
    by_cases hposition : first.position = second.position
    · exact Or.inr (h hfirst hsecond hposition)
    · exact Or.inl hposition

/-- Every physical tile claimed by the manifest belongs to an inventory. -/
def TilesIn (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) : Prop :=
  ∀ cell ∈ manifest, cell.tile ∈ tileSet

def tilesInB (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) : Bool :=
  manifest.all fun cell => decide (cell.tile ∈ tileSet)

theorem tilesInB_eq_true_iff (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) :
    manifest.tilesInB tileSet = true ↔ manifest.TilesIn tileSet := by
  simp [tilesInB, TilesIn]

theorem usesOnly {tileSet : Finset (PhysicalTile d Label)}
    {manifest : Manifest d Label} (htiles : manifest.TilesIn tileSet) :
    UsesOnly tileSet manifest.raw := by
  induction manifest with
  | nil =>
      intro position tile hvalue
      simp [raw, Configuration.empty] at hvalue
  | cons cell rest ih =>
      apply System.usesOnly_place
      · apply ih
        intro other hother
        exact htiles other (List.Mem.tail cell hother)
      · exact htiles cell (List.Mem.head rest)

end Manifest

/-- A parent position and the direction from it to the child. -/
structure ParentStep (d : ℕ) where
  parent : Geometry.Position d
  direction : Geometry.Direction d
  deriving DecidableEq

/-- Distinct support positions in rooted discovery order, with one parent
record aligned to every non-root position. -/
structure SpanningTreeCert (d : ℕ) where
  order : List (Geometry.Position d)
  parents : List (ParentStep d)
  deriving DecidableEq

/-- Check one actual positive-bond edge from an already discovered parent. -/
def parentStepOKB (law : Model.InteractionLaw (GluePort Label))
    (seed : RawAssembly d (GluePort Label))
    (seen : Finset (Geometry.Position d))
    (child : Geometry.Position d) (step : ParentStep d) : Bool :=
  match seed step.parent, seed child with
  | some parentTile, some childTile =>
      decide (step.parent ∈ seen) &&
        decide (child = Geometry.Position.translate step.direction.step
          step.parent) &&
        decide (0 < bondStrength law parentTile childTile step.direction)
  | _, _ => false

omit [DecidableEq Label] in
theorem parentStepOKB_eq_true_iff
    (law : Model.InteractionLaw (GluePort Label))
    (seed : RawAssembly d (GluePort Label))
    (seen : Finset (Geometry.Position d))
    (child : Geometry.Position d) (step : ParentStep d) :
    parentStepOKB law seed seen child step = true ↔
      ∃ parentTile childTile,
        seed step.parent = some parentTile ∧
        seed child = some childTile ∧
        ((step.parent ∈ seen ∧
          child = Geometry.Position.translate step.direction.step step.parent) ∧
          0 < bondStrength law parentTile childTile step.direction) := by
  unfold parentStepOKB
  split <;> simp_all [Bool.and_eq_true]

omit [DecidableEq Label] in
/-- Successful local checking supplies an edge of the actual positive binding
graph, with both endpoints in the seed support. -/
theorem parentStepOKB_restrictedEdge
    {law : Model.InteractionLaw (GluePort Label)}
    {seed : RawAssembly d (GluePort Label)}
    {seen : Finset (Geometry.Position d)}
    {child : Geometry.Position d} {step : ParentStep d}
    (hcheck : parentStepOKB law seed seen child step = true) :
    step.parent ∈ seen ∧
      Geometry.RestrictedEdge (Bonded law seed) seed.support
        step.parent child := by
  rcases (parentStepOKB_eq_true_iff law seed seen child step).mp hcheck with
    ⟨parentTile, childTile, hparent, hchild, ⟨hseen, hposition⟩, hbond⟩
  refine ⟨hseen, ?_, ?_, ?_⟩
  · simp [Configuration.support, hparent]
  · simp [Configuration.support, hchild]
  · refine ⟨Geometry.Face.based step.parent step.direction, rfl, ?_, ?_⟩
    · simpa using hposition.symm
    · unfold PositiveBond faceStrength
      simp only [Geometry.Face.based_cell, Geometry.Face.based_neighbor,
        Geometry.Face.based_direction, hparent]
      rw [← hposition, hchild]
      exact hbond

/-- Check the remainder of a rooted discovery order. -/
def walkOKB (law : Model.InteractionLaw (GluePort Label))
    (seed : RawAssembly d (GluePort Label)) :
    Finset (Geometry.Position d) → List (Geometry.Position d) →
      List (ParentStep d) → Bool
  | _, [], [] => true
  | seen, child :: children, step :: steps =>
      parentStepOKB law seed seen child step &&
        walkOKB law seed (insert child seen) children steps
  | _, _, _ => false

/-- Top-level tree check: one occupied root, exact support coverage, no repeated
positions, and a checked parent edge for every later position. -/
def treeOKB (law : Model.InteractionLaw (GluePort Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d) : Bool :=
  match tree.order with
  | [] => false
  | root :: rest =>
      decide tree.order.Nodup &&
        decide (tree.order.toFinset = manifest.supportFinset) &&
        decide (manifest.raw root ≠ none) &&
        walkOKB law manifest.raw {root} rest tree.parents

/-- Every position accumulated by the walk is occupied and reachable from the
root in the support-restricted physical binding graph. -/
def ReachInvariant (law : Model.InteractionLaw (GluePort Label))
    (seed : RawAssembly d (GluePort Label))
    (root : Geometry.Position d)
    (seen : Finset (Geometry.Position d)) : Prop :=
  ∀ position ∈ seen,
    position ∈ seed.support ∧
      Relation.ReflTransGen
        (Geometry.RestrictedEdge (Bonded law seed) seed.support)
        root position

omit [DecidableEq Label] in
theorem walkOKB_reaches
    {law : Model.InteractionLaw (GluePort Label)}
    {seed : RawAssembly d (GluePort Label)}
    {root : Geometry.Position d}
    {seen : Finset (Geometry.Position d)}
    {children : List (Geometry.Position d)}
    {steps : List (ParentStep d)}
    (hinvariant : ReachInvariant law seed root seen)
    (hwalk : walkOKB law seed seen children steps = true) :
    ∀ child ∈ children,
      child ∈ seed.support ∧
        Relation.ReflTransGen
          (Geometry.RestrictedEdge (Bonded law seed) seed.support)
          root child := by
  induction children generalizing seen steps with
  | nil => simp
  | cons child children ih =>
      cases steps with
      | nil => simp [walkOKB] at hwalk
      | cons step steps =>
          have hparts := Bool.and_eq_true_iff.mp hwalk
          have hedge := parentStepOKB_restrictedEdge hparts.1
          have hparent := hinvariant step.parent hedge.1
          have hchildReach := hparent.2.tail hedge.2
          have hinvariant' : ReachInvariant law seed root (insert child seen) := by
            intro position hposition
            rw [Finset.mem_insert] at hposition
            rcases hposition with rfl | hposition
            · exact ⟨hedge.2.2.1, hchildReach⟩
            · exact hinvariant position hposition
          intro queried hqueried
          rw [List.mem_cons] at hqueried
          rcases hqueried with rfl | hqueried
          · exact ⟨hedge.2.2.1, hchildReach⟩
          · exact ih hinvariant' hparts.2 queried hqueried

omit [DecidableEq Label] in
/-- A successful tree check exhibits one occupied root reaching the entire
physical support. -/
theorem treeOKB_root_reaches_support
    {law : Model.InteractionLaw (GluePort Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : treeOKB law manifest tree = true) :
    ∃ root,
      root ∈ manifest.raw.support ∧
      ∀ position ∈ manifest.raw.support,
        Relation.ReflTransGen
          (Geometry.RestrictedEdge (Bonded law manifest.raw)
            manifest.raw.support) root position := by
  cases horder : tree.order with
  | nil => simp [treeOKB, horder] at hcheck
  | cons root rest =>
      have hparts :
          ((tree.order.Nodup ∧
            tree.order.toFinset = manifest.supportFinset) ∧
            manifest.raw root ≠ none) ∧
            walkOKB law manifest.raw {root} rest tree.parents = true := by
        simpa [treeOKB, horder, Bool.and_eq_true] using hcheck
      rcases hparts with
        ⟨⟨⟨_hnodup, hcover⟩, hrootOccupied⟩, hwalk⟩
      have hroot : root ∈ manifest.raw.support := by
        simp [Configuration.support, hrootOccupied]
      have hinvariant : ReachInvariant law manifest.raw root {root} := by
        intro position hposition
        simp only [Finset.mem_singleton] at hposition
        subst position
        exact ⟨hroot, Relation.ReflTransGen.refl⟩
      have hrest := walkOKB_reaches hinvariant hwalk
      refine ⟨root, hroot, ?_⟩
      intro position hposition
      have hsupportFin : position ∈ manifest.supportFinset := by
        have hsupportSet :
            position ∈ (manifest.supportFinset : Set (Geometry.Position d)) := by
          rw [← Manifest.support_raw]
          exact hposition
        exact hsupportSet
      have hfinset : position ∈ tree.order.toFinset := by
        rw [hcover]
        exact hsupportFin
      rw [horder] at hfinset
      simp only [List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset] at hfinset
      rcases hfinset with rfl | hrestMem
      · exact Relation.ReflTransGen.refl
      · exact (hrest position hrestMem).2

omit [DecidableEq Label] in
theorem treeOKB_bindingConnected
    {law : Model.InteractionLaw (GluePort Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : treeOKB law manifest tree = true) :
    BindingConnected law manifest.raw := by
  rcases treeOKB_root_reaches_support hcheck with
    ⟨root, _hroot, hreaches⟩
  intro first hfirst second hsecond
  have hfirstRoot := Geometry.reflTransGen_symm_of_symm
    (fun _ _ edge => ⟨edge.2.1, edge.1, edge.2.2.symm⟩)
    (hreaches first hfirst)
  exact hfirstRoot.trans (hreaches second hsecond)

omit [DecidableEq Label] in
/-- Positive binding connectivity projects to ordinary grid connectivity. -/
theorem bindingConnected_gridConnected
    {law : Model.InteractionLaw (GluePort Label)}
    {seed : RawAssembly d (GluePort Label)}
    (hconnected : BindingConnected law seed) :
  Geometry.ConnectedWithin Geometry.Adjacent seed.support := by
  intro first hfirst second hsecond
  have hmono :
      Geometry.RestrictedEdge (Bonded law seed) seed.support ≤
        Geometry.RestrictedEdge Geometry.Adjacent seed.support := by
    intro _ _ edge
    exact ⟨edge.1, edge.2.1, edge.2.2.adjacent⟩
  exact Relation.ReflTransGen.mono hmono first second
    (hconnected hfirst hsecond)

omit [DecidableEq Label] in
theorem treeOKB_nonempty
    {law : Model.InteractionLaw (GluePort Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : treeOKB law manifest tree = true) :
    manifest.raw.support.Nonempty := by
  rcases treeOKB_root_reaches_support hcheck with ⟨root, hroot, _⟩
  exact ⟨root, hroot⟩

omit [DecidableEq Label] in
theorem treeOKB_isAssembly
    {law : Model.InteractionLaw (GluePort Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : treeOKB law manifest tree = true) :
  IsAssembly manifest.raw :=
  ⟨treeOKB_nonempty hcheck,
    bindingConnected_gridConnected (treeOKB_bindingConnected hcheck)⟩

omit [DecidableEq Label] in
theorem treeOKB_stable
    {law : Model.InteractionLaw (GluePort Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : treeOKB law manifest tree = true) :
    Stable 1 law manifest.raw :=
  stable_one_of_bindingConnected (treeOKB_bindingConnected hcheck)

def seedGraphCheckB (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d) : Bool :=
  manifest.valueConsistentB && manifest.tilesInB tileSet &&
    treeOKB physics.interactionLaw manifest tree

structure CheckedSeedFacts (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) : Prop where
  valueConsistent : manifest.ValueConsistent
  finite : manifest.raw.support.Finite
  nonempty : manifest.raw.support.Nonempty
  usesOnly : UsesOnly tileSet manifest.raw
  bindingConnected : BindingConnected physics.interactionLaw manifest.raw
  isAssembly : IsAssembly manifest.raw
  stable : Stable 1 physics.interactionLaw manifest.raw

theorem seedGraphCheckB_sound
    {physics : GluePhysics Label}
    {tileSet : Finset (PhysicalTile d Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : seedGraphCheckB physics tileSet manifest tree = true) :
    CheckedSeedFacts physics tileSet manifest := by
  have hparts := Bool.and_eq_true_iff.mp hcheck
  have hprefix := Bool.and_eq_true_iff.mp hparts.1
  have hconsistent :=
    (Manifest.valueConsistentB_eq_true_iff manifest).mp hprefix.1
  have htiles :=
    (Manifest.tilesInB_eq_true_iff tileSet manifest).mp hprefix.2
  have htree := hparts.2
  exact
    { valueConsistent := hconsistent
      finite := manifest.finite_support
      nonempty := treeOKB_nonempty htree
      usesOnly := Manifest.usesOnly htiles
      bindingConnected := treeOKB_bindingConnected htree
      isAssembly := treeOKB_isAssembly htree
      stable := treeOKB_stable htree }

/-- A successful finite certificate packages a genuine temperature-one aTAM
system without accepting stability or assembly proofs from the compiler. -/
def systemOfCheckedSeed (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hcheck : seedGraphCheckB physics tileSet manifest tree = true) :
    System d Label :=
  let facts := seedGraphCheckB_sound hcheck
  { glue := physics
    tileSet := tileSet
    seed := manifest.raw
    temperature := 1
    temperature_pos := by omega
    seed_finite := facts.finite
    seed_isAssembly := facts.isAssembly
    seed_usesOnly := facts.usesOnly
    seed_stable := facts.stable }

end FiniteSeed

end Checker

end Tile


