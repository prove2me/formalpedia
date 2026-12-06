-- Prove2me | Definitions.hex_bf.hex_68.Def_Tile_Movies_Counterexamples_TranslatedSeedBoundary
-- name    : Tile_Movies_Counterexamples_TranslatedSeedBoundary
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:34:19.346929+00:00
-- url     : https://prove2.me/theorems/bf68ae3d-2096-4b13-815b-54355a046f45
-- title:
--   Tile.Movies.Counterexamples.TranslatedSeedBoundary
-- statement:
--   A nonzero-translation multi-tile-seed window bond regression.
--
--   Definition layer of module `Tile.Movies.Counterexamples.TranslatedSeedBoundary` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/Counterexamples/TranslatedSeedBoundary.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Mathlib.Data.Fin.VecNotation
import Definitions.hex_1d.hex_25.Def_Tile_Movies_SeededSplice

namespace Tile

namespace Movies

namespace Counterexamples

namespace TranslatedSeedBoundary

open ATAM

/-- Two glue identities suffice: the window-crossing glue and the chain glue. -/
abbrev Label := Bool

/-- Both glues have strength one; the system temperature is also one. -/
def gluePhysics : GluePhysics Label where
  strength := fun _ => 1

/-- The eastward direction, along the positive first axis. -/
def east : Geometry.Direction 2 := ⟨0, Geometry.AxisSign.positive⟩

/-- The westward direction, opposite to `east`. -/
def west : Geometry.Direction 2 := east.opposite

/-- The northward direction, along the positive second axis. -/
def north : Geometry.Direction 2 := ⟨1, Geometry.AxisSign.positive⟩

/-- The southward direction, opposite to `north`. -/
def south : Geometry.Direction 2 := north.opposite

/-- The glue exposed eastward by both seed tiles across the two windows. -/
def boundaryGlue : Label := false

/-- The glue joining `A` to `B` vertically and `C` to `Y` horizontally. -/
def chainGlue : Label := true

/-- Seed tile `A`: boundary glue east, chain glue north toward `B`. -/
def tileA : TileType 2 (GluePort Label) := fun direction =>
  if direction = east then some boundaryGlue
  else if direction = north then some chainGlue
  else none

/-- Seed tile `B`: boundary glue east, chain glue south toward `A`. -/
def tileB : TileType 2 (GluePort Label) := fun direction =>
  if direction = east then some boundaryGlue
  else if direction = south then some chainGlue
  else none

/-- Growth tile `C`: binds westward to the boundary glue and exposes the
chain glue eastward. -/
def tileC : TileType 2 (GluePort Label) := fun direction =>
  if direction = west then some boundaryGlue
  else if direction = east then some chainGlue
  else none

/-- Growth tile `Y`: binds westward to the chain glue and exposes nothing. -/
def tileY : TileType 2 (GluePort Label) := fun direction =>
  if direction = west then some chainGlue else none

/-- Anchor coordinate of seed tile `A`. -/
def aPos : Geometry.Position 2 := ![0, 0]

/-- Coordinate of seed tile `B`, one step north of `A`. -/
def bPos : Geometry.Position 2 := ![0, 1]

/-- The left history's growth cell, east of `A` on row zero. -/
def cLeftPos : Geometry.Position 2 := ![1, 0]

/-- The right history's first growth cell, east of `B` on row one. -/
def cRightPos : Geometry.Position 2 := ![1, 1]

/-- The right history's second growth cell, east of its `C`. -/
def yPos : Geometry.Position 2 := ![2, 1]

/-- The nonzero translation carrying the base window onto its shifted copy. -/
def shift : Geometry.Position 2 := ![0, 1]

/-- The hybrid witness cell: row zero, column two. -/
def witnessPos : Geometry.Position 2 := ![2, 0]

/-- Stepping west from the left growth cell reaches `A`. -/
theorem west_neighbor_cLeft :
    Geometry.Position.translate west.step cLeftPos = aPos := by decide

/-- Stepping west from the right growth cell reaches `B`. -/
theorem west_neighbor_cRight :
    Geometry.Position.translate west.step cRightPos = bPos := by decide

/-- Stepping west from the `Y` cell reaches the right growth cell. -/
theorem west_neighbor_yPos :
    Geometry.Position.translate west.step yPos = cRightPos := by decide

/-- Stepping north from `A` reaches `B`. -/
theorem north_neighbor_aPos :
    Geometry.Position.translate north.step aPos = bPos := by decide

/-- Stepping south from `B` reaches `A`. -/
theorem south_neighbor_bPos :
    Geometry.Position.translate south.step bPos = aPos := by decide

/-- The two-tile seed: `A` anchored at the origin, `B` directly above. -/
def rawSeed : RawAssembly 2 (GluePort Label) := fun p =>
  if p = aPos then some tileA else if p = bPos then some tileB else none

/-- The seed holds `A` at its anchor. -/
@[simp]
theorem rawSeed_aPos : rawSeed aPos = some tileA := by
  simp [rawSeed]

/-- The seed holds `B` one step north of the anchor. -/
@[simp]
theorem rawSeed_bPos : rawSeed bPos = some tileB := by
  have h : bPos ≠ aPos := by decide
  simp [rawSeed, h]

/-- Every other coordinate is empty in the seed. -/
theorem rawSeed_of_ne {p : Geometry.Position 2}
    (ha : p ≠ aPos) (hb : p ≠ bPos) : rawSeed p = none := by
  simp [rawSeed, ha, hb]

/-- The seed support is exactly the two-cell column. -/
theorem rawSeed_support : rawSeed.support = {aPos, bPos} := by
  ext p
  by_cases ha : p = aPos
  · simp [Configuration.support, rawSeed, ha]
  · by_cases hb : p = bPos
    · simp [Configuration.support, rawSeed, hb,
        show bPos ≠ aPos by decide]
    · simp [Configuration.support, rawSeed, ha, hb]

/-- The two seed cells form a nonempty grid-connected assembly, joined by
the vertical unit step. -/
theorem rawSeed_isAssembly : IsAssembly rawSeed := by
  rw [IsAssembly, rawSeed_support]
  refine ⟨⟨aPos, Set.mem_insert _ _⟩, ?_⟩
  have hmemA : aPos ∈ ({aPos, bPos} : Set (Geometry.Position 2)) :=
    Set.mem_insert _ _
  have hmemB : bPos ∈ ({aPos, bPos} : Set (Geometry.Position 2)) :=
    Set.mem_insert_of_mem _ rfl
  have hup : Geometry.RestrictedEdge Geometry.Adjacent
      ({aPos, bPos} : Set (Geometry.Position 2)) aPos bPos :=
    ⟨hmemA, hmemB, north, north_neighbor_aPos.symm⟩
  have hdown : Geometry.RestrictedEdge Geometry.Adjacent
      ({aPos, bPos} : Set (Geometry.Position 2)) bPos aPos :=
    ⟨hmemB, hmemA, south, south_neighbor_bPos.symm⟩
  intro p hp q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hup
  · exact Relation.ReflTransGen.single hdown
  · exact Relation.ReflTransGen.refl

/-- The internal vertical seed bond, read from `A`'s north face, is a genuine
positive bond of the seed assembly. -/
theorem seed_vertical_positive_up :
    PositiveBond gluePhysics.interactionLaw rawSeed
      (Geometry.Face.based aPos north) := by
  change 0 < faceStrength gluePhysics.interactionLaw rawSeed
    (Geometry.Face.based aPos north)
  simp only [faceStrength, Geometry.Face.based_cell,
    Geometry.Face.based_neighbor, north_neighbor_aPos, rawSeed_aPos,
    rawSeed_bPos]
  simp [bondStrength, tileA, tileB, east, north, south, chainGlue,
    gluePhysics, GluePhysics.interactionLaw, Geometry.Direction.opposite,
    Geometry.AxisSign.opposite]

/-- The same physical seed bond read from `B`'s south face. -/
theorem seed_vertical_positive_down :
    PositiveBond gluePhysics.interactionLaw rawSeed
      (Geometry.Face.based bPos south) := by
  change 0 < faceStrength gluePhysics.interactionLaw rawSeed
    (Geometry.Face.based bPos south)
  simp only [faceStrength, Geometry.Face.based_cell,
    Geometry.Face.based_neighbor, south_neighbor_bPos, rawSeed_aPos,
    rawSeed_bPos]
  simp [bondStrength, tileA, tileB, east, north, south, chainGlue,
    gluePhysics, GluePhysics.interactionLaw, Geometry.Direction.opposite,
    Geometry.AxisSign.opposite]

/-- The seed support is connected through positive bonds: the one vertical
chain-glue bond joins its two cells. -/
theorem rawSeed_bindingConnected :
    BindingConnected gluePhysics.interactionLaw rawSeed := by
  rw [BindingConnected, rawSeed_support]
  have hmemA : aPos ∈ ({aPos, bPos} : Set (Geometry.Position 2)) :=
    Set.mem_insert _ _
  have hmemB : bPos ∈ ({aPos, bPos} : Set (Geometry.Position 2)) :=
    Set.mem_insert_of_mem _ rfl
  have hup : Geometry.RestrictedEdge
      (Bonded gluePhysics.interactionLaw rawSeed)
      ({aPos, bPos} : Set (Geometry.Position 2)) aPos bPos := by
    refine ⟨hmemA, hmemB, Geometry.Face.based aPos north, rfl, ?_, ?_⟩
    · rw [Geometry.Face.based_neighbor]
      exact north_neighbor_aPos
    · exact seed_vertical_positive_up
  have hdown : Geometry.RestrictedEdge
      (Bonded gluePhysics.interactionLaw rawSeed)
      ({aPos, bPos} : Set (Geometry.Position 2)) bPos aPos := by
    refine ⟨hmemB, hmemA, Geometry.Face.based bPos south, rfl, ?_, ?_⟩
    · rw [Geometry.Face.based_neighbor]
      exact south_neighbor_bPos
    · exact seed_vertical_positive_down
  intro p hp q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hup
  · exact Relation.ReflTransGen.single hdown
  · exact Relation.ReflTransGen.refl

/-- Required fact 1a: the two-tile seed is stable at temperature one. -/
theorem rawSeed_stable : Stable 1 gluePhysics.interactionLaw rawSeed :=
  stable_one_of_bindingConnected rawSeed_bindingConnected

/-- The four-tile inventory. -/
def tileSet : Finset (TileType 2 (GluePort Label)) :=
  {tileA, tileB, tileC, tileY}

/-- Every occupied seed cell uses an inventory tile. -/
theorem rawSeed_usesOnly : UsesOnly tileSet rawSeed := by
  intro p tile hp
  by_cases ha : p = aPos
  · subst p
    rw [rawSeed_aPos] at hp
    have htile : tile = tileA := Option.some.inj hp.symm
    simp [tileSet, htile]
  · by_cases hb : p = bPos
    · subst p
      rw [rawSeed_bPos] at hp
      have htile : tile = tileB := Option.some.inj hp.symm
      simp [tileSet, htile]
    · rw [rawSeed_of_ne ha hb] at hp
      contradiction

/-- The temperature-one system anchored at the connected two-tile seed. -/
def system : System 2 Label where
  glue := gluePhysics
  tileSet := tileSet
  seed := rawSeed
  temperature := 1
  temperature_pos := by decide
  seed_finite := by
    rw [rawSeed_support]
    exact (Set.finite_singleton bPos).insert aPos
  seed_isAssembly := rawSeed_isAssembly
  seed_usesOnly := rawSeed_usesOnly
  seed_stable := rawSeed_stable

/-- The system seed is the two-tile raw seed. -/
theorem system_seed_eq : system.seed = rawSeed := rfl

/-- The base window: true exactly on row `y = 0` at `x = 1` and `x = 2`,
expressed as a total side predicate. -/
def window : Geometry.Window 2 := fun p =>
  decide (p 1 = 0 ∧ (p 0 = 1 ∨ p 0 = 2))

/-- Definitional restatement of based-face boundary membership as a Boolean
side disagreement; this is what the finite window computations decide. -/
theorem based_mem_boundary_iff (w : Geometry.Window 2)
    (p : Geometry.Position 2) (e : Geometry.Direction 2) :
    Geometry.Face.based p e ∈ w.boundary ↔
      w p ≠ w (Geometry.Position.translate e.step p) := Iff.rfl

/-- `C` may attach east of `A`: the single matching west boundary glue meets
the temperature-one threshold. -/
theorem cLeft_canAttach :
    system.CanAttach system.seedState cLeftPos tileC := by
  refine ⟨by simp [system, tileSet], ?_⟩
  apply enabledAt_of_singleSideSufficient
  · change rawSeed cLeftPos = none
    exact rawSeed_of_ne (by decide) (by decide)
  · refine ⟨west, ?_⟩
    change 1 ≤ contribution gluePhysics.interactionLaw rawSeed cLeftPos
      tileC west
    simp only [contribution, west_neighbor_cLeft, rawSeed_aPos]
    simp [bondStrength, tileA, tileC, east, west, boundaryGlue,
      gluePhysics, GluePhysics.interactionLaw]

/-- Final state of the left history: seed plus `C` at `(1,0)`. -/
def leftFinal : system.State :=
  system.attachState system.seedState cLeftPos tileC cLeft_canAttach

/-- The left history's single chronological placement. -/
def leftPlacement : system.Placement := ⟨cLeftPos, tileC⟩

/-- The left placement history. -/
def leftPlacements : List system.Placement := [leftPlacement]

/-- `C` may attach east of `B` in the shifted pocket. -/
theorem cRight_canAttach :
    system.CanAttach system.seedState cRightPos tileC := by
  refine ⟨by simp [system, tileSet], ?_⟩
  apply enabledAt_of_singleSideSufficient
  · change rawSeed cRightPos = none
    exact rawSeed_of_ne (by decide) (by decide)
  · refine ⟨west, ?_⟩
    change 1 ≤ contribution gluePhysics.interactionLaw rawSeed cRightPos
      tileC west
    simp only [contribution, west_neighbor_cRight, rawSeed_bPos]
    simp [bondStrength, tileB, tileC, east, west, boundaryGlue,
      gluePhysics, GluePhysics.interactionLaw]

/-- Intermediate right state: seed plus `C` at `(1,1)`. -/
def rightMid : system.State :=
  system.attachState system.seedState cRightPos tileC cRight_canAttach

/-- The intermediate right assembly is the seed with `C` placed. -/
theorem rightMid_val : rightMid.1 = rawSeed.place cRightPos tileC := by
  rw [rightMid, system.attachState_val]
  rfl

/-- The intermediate right state holds `C` at its cell. -/
theorem rightMid_cRight : rightMid.1 cRightPos = some tileC := by
  rw [rightMid_val]
  exact Configuration.place_same _ _ _

/-- The `Y` cell is still vacant in the intermediate right state. -/
theorem rightMid_yPos_vacant : rightMid.1 yPos = none := by
  rw [rightMid_val,
    Configuration.place_of_ne _ tileC (show yPos ≠ cRightPos by decide)]
  exact rawSeed_of_ne (by decide) (by decide)

/-- `Y` may attach east of the freshly placed right `C` through the single
matching chain glue. -/
theorem y_canAttach : system.CanAttach rightMid yPos tileY := by
  refine ⟨by simp [system, tileSet], ?_⟩
  apply enabledAt_of_singleSideSufficient
  · exact rightMid_yPos_vacant
  · refine ⟨west, ?_⟩
    change 1 ≤ contribution gluePhysics.interactionLaw rightMid.1 yPos
      tileY west
    simp only [contribution, west_neighbor_yPos, rightMid_cRight]
    simp [bondStrength, tileC, tileY, east, west, chainGlue, gluePhysics,
      GluePhysics.interactionLaw, Geometry.Direction.opposite,
      Geometry.AxisSign.opposite]

/-- Final state of the right history: seed plus `C` at `(1,1)` and `Y` at
`(2,1)`. -/
def rightFinal : system.State :=
  system.attachState rightMid yPos tileY y_canAttach

/-- The right history's first chronological placement. -/
def cRightPlacement : system.Placement := ⟨cRightPos, tileC⟩

/-- The right history's second chronological placement. -/
def yPlacement : system.Placement := ⟨yPos, tileY⟩

/-- The right placement history, in chronological order. -/
def rightPlacements : List system.Placement := [cRightPlacement, yPlacement]

/-- `A`'s east glue crossing the base window at time zero. -/
def aEastEvent : Event 2 Label := ⟨aPos, east, boundaryGlue⟩

/-- `B`'s east glue crossing the shifted window at time zero. -/
def bEastEvent : Event 2 Label := ⟨bPos, east, boundaryGlue⟩

/-- The left `C` placement's single observable event: its west boundary
glue. -/
def cLeftEvent : Event 2 Label := ⟨cLeftPos, west, boundaryGlue⟩

/-- The right `C` placement's single observable event in the shifted
window. -/
def cRightEvent : Event 2 Label := ⟨cRightPos, west, boundaryGlue⟩

/-- The first natural-frame hybrid assembly, named for the cell computations
below. -/
def firstHybrid : RawAssembly 2 (GluePort Label) :=
  hybridRaw window shift leftFinal.1 rightFinal.1

end TranslatedSeedBoundary

end Counterexamples

end Movies

end Tile


