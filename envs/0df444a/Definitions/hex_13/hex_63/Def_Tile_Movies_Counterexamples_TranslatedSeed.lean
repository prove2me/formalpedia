-- Prove2me | Definitions.hex_13.hex_63.Def_Tile_Movies_Counterexamples_TranslatedSeed
-- name    : Tile_Movies_Counterexamples_TranslatedSeed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:28:14.979121+00:00
-- url     : https://prove2.me/theorems/13634f64-a99b-4596-b497-01debef8454c
-- title:
--   Tile.Movies.Counterexamples.TranslatedSeed
-- statement:
--   A translated-seed counterexample to the printed second window splice.
--
--   Definition layer of module `Tile.Movies.Counterexamples.TranslatedSeed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/Counterexamples/TranslatedSeed.lean

import Mathlib.Data.Fin.VecNotation
import Definitions.hex_24.hex_7b.Def_Tile_ATAM_Terminal
import Definitions.hex_15.hex_2d.Def_Tile_Movies_Splice

namespace Tile

namespace Movies

namespace Counterexamples

namespace TranslatedSeed

open ATAM

/-- The sole glue label is immaterial because every tile face is blank. -/
abbrev Label := Unit

/-- Arbitrary standard glue physics; no face carries the label. -/
def gluePhysics : GluePhysics Label where
  strength := fun _ => 1

/-- The only tile type has a blank port on every face. -/
def blankTile : TileType 2 (GluePort Label) := fun _ => none

/-- The fixed seed coordinate. -/
def origin : Geometry.Position 2 := ![0, 0]

/-- Translation separating the two congruent windows. -/
def shift : Geometry.Position 2 := ![2, 0]

/-- The singleton anchored seed. -/
def rawSeed : RawAssembly 2 (GluePort Label) := fun p =>
  if p = origin then some blankTile else none

/-- The seed places the blank tile at its anchored coordinate. -/
@[simp]
theorem rawSeed_origin : rawSeed origin = some blankTile := by
  simp [rawSeed]

/-- Every coordinate other than the anchor is empty in the seed. -/
theorem rawSeed_of_ne {p : Geometry.Position 2} (h : p ≠ origin) :
    rawSeed p = none := by
  simp [rawSeed, h]

/-- The seed support is exactly the anchored singleton. -/
theorem rawSeed_support : rawSeed.support = {origin} := by
  ext p
  simp [Configuration.support, rawSeed]

/-- A singleton support is a connected nonempty grid assembly. -/
theorem rawSeed_isAssembly : IsAssembly rawSeed := by
  rw [IsAssembly, rawSeed_support]
  constructor
  · exact Set.singleton_nonempty origin
  · intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact Relation.ReflTransGen.refl

/-- A singleton is binding-connected, independently of its blank faces. -/
theorem rawSeed_bindingConnected :
    BindingConnected gluePhysics.interactionLaw rawSeed := by
  rw [BindingConnected, rawSeed_support]
  intro p hp q hq
  simp only [Set.mem_singleton_iff] at hp hq
  subst p
  subst q
  exact Relation.ReflTransGen.refl

/-- The singleton seed is stable at temperature one. -/
theorem rawSeed_stable : Stable 1 gluePhysics.interactionLaw rawSeed :=
  stable_one_of_bindingConnected rawSeed_bindingConnected

/-- The fixed one-tile inventory. -/
def tileSet : Finset (TileType 2 (GluePort Label)) := {blankTile}

/-- Every occupied seed tile belongs to the singleton inventory. -/
theorem rawSeed_usesOnly : UsesOnly tileSet rawSeed := by
  intro p tile hp
  by_cases h : p = origin
  · subst p
    rw [rawSeed_origin] at hp
    have : tile = blankTile := Option.some.inj hp.symm
    simp [tileSet, this]
  · rw [rawSeed_of_ne h] at hp
    contradiction

/-- The anchored temperature-one system used by the counterexample. -/
def system : System 2 Label where
  glue := gluePhysics
  tileSet := tileSet
  seed := rawSeed
  temperature := 1
  temperature_pos := by decide
  seed_finite := by
    rw [rawSeed_support]
    exact Set.finite_singleton origin
  seed_isAssembly := rawSeed_isAssembly
  seed_usesOnly := rawSeed_usesOnly
  seed_stable := rawSeed_stable

/-- A vertical halfspace whose boundary lies immediately east of the seed. -/
def window : Geometry.Window 2 := fun p => decide (1 ≤ p 0)

/-- Both source histories are the zero-placement seed history. -/
theorem seedRun : system.PlacementRun system.seedState [] system.seedState :=
  System.PlacementRun.nil system.seedState

/-- The two complete placement movies are equal after coordinate
normalization; both are empty. -/
theorem empty_movies_agree :
    movieOf ([] : List system.Placement) window =
      Movies.translate (-shift)
        (movieOf ([] : List system.Placement) (window.translate shift)) := by
  rfl

/-- The raw assembly asserted by the printed second conclusion in this
instance: the seed-side component of the second source translated by
`-shift`, with an empty opposite component. -/
def printedSecondHybrid : RawAssembly 2 (GluePort Label) :=
  rawSeed.translate (-shift)

end TranslatedSeed

end Counterexamples

end Movies

end Tile


