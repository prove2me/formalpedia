-- Prove2me | Definitions.hex_2f.hex_cb.Def_Tile_Simulation_CanonicalTarget
-- name    : Tile_Simulation_CanonicalTarget
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:25:06.28414+00:00
-- url     : https://prove2.me/theorems/2fcb7481-c919-4d2a-89fc-3a4ffb19cb05
-- title:
--   Tile.Simulation.CanonicalTarget
-- statement:
--   Canonical first-order target codes.
--
--   Definition layer of module `Tile.Simulation.CanonicalTarget` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Simulation/CanonicalTarget.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
import Mathlib.Computability.Primrec.List

namespace Tile

namespace Simulation

open ATAM

/-- The serialization bit of an axis sign: `negative ↦ 0`, `positive ↦ 1`.
Fixing this bit once makes every face list position semantically
unambiguous. -/
def directionSignBit : Geometry.AxisSign → ℕ
  | .negative => 0
  | .positive => 1

/-- The canonical serial position `2 * axis + signBit` of a face inside a tile
code's face list. -/
def directionIndex {d : ℕ} (e : Geometry.Direction d) : ℕ :=
  2 * e.axis + directionSignBit e.sign

/-- A runtime lattice coordinate vector: one integer per axis, in axis order.
This is pure first-order data; no dimension is baked into the carrier. -/
structure PositionCode where
  coords : List ℤ

namespace PositionCode

/-- Position codes are literally integer lists.  The equivalence powers the
`Primcodable` instance without any bespoke encoding. -/
def equivList : PositionCode ≃ List ℤ where
  toFun code := code.coords
  invFun coords := ⟨coords⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable PositionCode :=
  Primcodable.ofEquiv (List ℤ) equivList

/-- Total deterministic decoding at dimension `d`: coordinate `i` reads the
`i`-th list entry, every missing entry defaults to `0`, and excess entries are
ignored.  Validity separately demands arity exactly `d`, so on well-formed
codes this is the evident bijection with `ℤ^d`. -/
def decode (d : ℕ) (code : PositionCode) : Geometry.Position d := fun i =>
  code.coords.getD i 0

end PositionCode

/-- A runtime tile: one optional glue id for each of the `2 * d` faces,
listed in the canonical order `2 * axis + signBit`. -/
structure TileCode where
  faces : List (Option ℕ)

namespace TileCode

/-- Tile codes are literally optional-glue lists. -/
def equivList : TileCode ≃ List (Option ℕ) where
  toFun code := code.faces
  invFun faces := ⟨faces⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable TileCode :=
  Primcodable.ofEquiv (List (Option ℕ)) equivList

/-- The all-blank tile code: the deterministic default decoded from every
out-of-range tile id.  Its decoded faces are all blank because `getD` on the
empty list always returns the default port. -/
def blank : TileCode := ⟨[]⟩

end TileCode

/-- A complete first-order description of one finite target tile system:
glue strengths by glue id, tiles by tile id, the finite seed as
coordinate/tile-id pairs, and the temperature.  The dimension parameter `d`
fixes the intended decoding lattice; the runtime fields are dimension-free
first-order data. -/
structure CanonicalTargetCode (d : ℕ) where
  glueStrengths : List ℕ
  tiles : List TileCode
  seed : List (PositionCode × ℕ)
  temperature : ℕ

namespace CanonicalTargetCode

variable {d : ℕ}

/-- Target codes are tuples of first-order lists and one numeral.  The
equivalence powers the `Primcodable` instance. -/
def equivData (d : ℕ) :
    CanonicalTargetCode d ≃
      List ℕ × List TileCode × List (PositionCode × ℕ) × ℕ where
  toFun code := (code.glueStrengths, code.tiles, code.seed, code.temperature)
  invFun data := ⟨data.1, data.2.1, data.2.2.1, data.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable (CanonicalTargetCode d) :=
  Primcodable.ofEquiv _ (equivData d)

/-- The decoded glue alphabet: exactly one glue identity per strength entry.
Using `Fin glueStrengths.length` makes the alphabet a canonical finite type
determined by the code, with decidable equality for free. -/
abbrev Label (code : CanonicalTargetCode d) : Type :=
  Fin code.glueStrengths.length

/-- The decoded glue physics: glue `g` has exactly its listed strength.  No
default is needed because the alphabet is indexed by the list itself. -/
def gluePhysics (code : CanonicalTargetCode d) : GluePhysics code.Label where
  strength g := code.glueStrengths[(g : ℕ)]'g.isLt

/-- Total deterministic decoding of one face of a tile code.  A missing list
entry decodes to the blank port, an explicit `none` entry decodes to the blank
port, and an out-of-range glue id also decodes to the blank port.  Validity
separately excludes the out-of-range case, so on valid codes only the first
two (intended) cases occur. -/
def facePort (code : CanonicalTargetCode d) (tile : TileCode)
    (e : Geometry.Direction d) : GluePort code.Label :=
  match tile.faces.getD (directionIndex e) none with
  | none => none
  | some glueId =>
      if h : glueId < code.glueStrengths.length then some ⟨glueId, h⟩
      else none

/-- Total deterministic decoding of a tile code as a fixed-orientation tile
type over the decoded glue alphabet. -/
def decodeTile (code : CanonicalTargetCode d) (tile : TileCode) :
    TileType d (GluePort code.Label) := fun e =>
  code.facePort tile e

/-- Total deterministic decoding of a runtime tile id.  Ids beyond the
inventory decode to the all-blank tile; validity separately excludes them, so
the default never occurs in packaged systems. -/
def tileOfId (code : CanonicalTargetCode d) (tileId : ℕ) :
    TileType d (GluePort code.Label) :=
  code.decodeTile (code.tiles.getD tileId TileCode.blank)

/-- The decoded finite tile inventory: the semantic image of the tile list. -/
def tileFinset (code : CanonicalTargetCode d) :
    Finset (TileType d (GluePort code.Label)) :=
  (code.tiles.map code.decodeTile).toFinset

/-- In-range tile ids decode into the decoded inventory. -/
theorem tileOfId_mem_tileFinset (code : CanonicalTargetCode d) {tileId : ℕ}
    (h : tileId < code.tiles.length) :
    code.tileOfId tileId ∈ code.tileFinset := by
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨code.tiles.getD tileId TileCode.blank, ?_, rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-- Total deterministic decoding of the finite seed list as a raw target
assembly.  The first entry whose decoded position matches the queried cell
supplies the tile; absent matches leave the cell vacant. -/
def decodeSeed (code : CanonicalTargetCode d) :
    RawAssembly d (GluePort code.Label) := fun p =>
  match code.seed.find? fun entry => decide (entry.1.decode d = p) with
  | none => none
  | some entry => some (code.tileOfId entry.2)

/-- Occupancy inversion for the decoded seed: every occupied cell is decoded
from a listed entry whose position decodes to that cell. -/
theorem decodeSeed_eq_some {code : CanonicalTargetCode d}
    {p : Geometry.Position d} {tile : TileType d (GluePort code.Label)}
    (h : code.decodeSeed p = some tile) :
    ∃ entry ∈ code.seed,
      entry.1.decode d = p ∧ code.tileOfId entry.2 = tile := by
  simp only [decodeSeed] at h
  split at h
  · exact absurd h (by simp)
  · next entry hfind =>
      have hpred := List.find?_some hfind
      exact ⟨entry, List.mem_of_find?_eq_some hfind,
        of_decide_eq_true hpred, Option.some.inj h⟩

/-- Raw-seed finiteness from the finite entry list: the decoded seed occupies
only decoded entry positions, of which there are finitely many.  This holds
for every code, valid or not. -/
theorem decodeSeed_support_finite (code : CanonicalTargetCode d) :
    code.decodeSeed.support.Finite := by
  apply Set.Finite.subset
    (code.seed.map fun entry => entry.1.decode d).toFinset.finite_toSet
  intro p hp
  rcases hcell : code.decodeSeed p with _ | tile
  · exact absurd hcell hp
  · rcases decodeSeed_eq_some hcell with ⟨entry, hmem, hpos, _⟩
    exact Finset.mem_coe.mpr
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨entry, hmem, hpos⟩))

/-- Inventory use for the decoded seed, given in-range seed tile ids: every
decoded seed tile is the decoding of a listed inventory tile. -/
theorem decodeSeed_usesOnly (code : CanonicalTargetCode d)
    (hlt : ∀ entry ∈ code.seed, entry.2 < code.tiles.length) :
    UsesOnly code.tileFinset code.decodeSeed := by
  intro p tile htile
  rcases decodeSeed_eq_some htile with ⟨entry, hmem, _, htileEq⟩
  rw [← htileEq]
  exact code.tileOfId_mem_tileFinset (hlt entry hmem)

/-- Well-formedness of a canonical target code:

* every tile lists exactly the `2 * d` canonical faces;
* every named glue id is in range;
* every seed coordinate vector has arity exactly `d`;
* every seed tile id is in range;
* no two listed tiles decode to the same semantic tile;
* no two seed entries decode to the same position;
* the temperature is positive;
* the decoded seed is a nonempty connected assembly;
* the decoded seed is stable at the coded temperature.

The first six clauses exclude malformed syntax; the last three are the exact
semantic obligations of the standard `System` interface, stated about the
deterministic projections themselves. -/
structure Valid (code : CanonicalTargetCode d) : Prop where
  faces_length : ∀ tile ∈ code.tiles, tile.faces.length = 2 * d
  glue_lt : ∀ tile ∈ code.tiles, ∀ glueId : ℕ,
    some glueId ∈ tile.faces → glueId < code.glueStrengths.length
  coords_length : ∀ entry ∈ code.seed, entry.1.coords.length = d
  tileId_lt : ∀ entry ∈ code.seed, entry.2 < code.tiles.length
  tiles_nodup : (code.tiles.map code.decodeTile).Nodup
  seed_positions_nodup : (code.seed.map fun entry => entry.1.decode d).Nodup
  temperature_pos : 0 < code.temperature
  seed_isAssembly : IsAssembly code.decodeSeed
  seed_stable :
    Stable code.temperature code.gluePhysics.interactionLaw code.decodeSeed

/-- The exact initialized target system of a valid code.  Glue physics,
inventory, seed, and temperature are the deterministic projections of the
code; the `Valid` witness only discharges the interface proofs and leaves no
trace in the data. -/
def system (code : CanonicalTargetCode d) (hvalid : code.Valid) :
    System d code.Label where
  glue := code.gluePhysics
  tileSet := code.tileFinset
  seed := code.decodeSeed
  temperature := code.temperature
  temperature_pos := hvalid.temperature_pos
  seed_finite := code.decodeSeed_support_finite
  seed_isAssembly := hvalid.seed_isAssembly
  seed_usesOnly := code.decodeSeed_usesOnly hvalid.tileId_lt
  seed_stable := hvalid.seed_stable

@[simp]
theorem system_glue (code : CanonicalTargetCode d) (hvalid : code.Valid) :
    (code.system hvalid).glue = code.gluePhysics := rfl

@[simp]
theorem system_tileSet (code : CanonicalTargetCode d) (hvalid : code.Valid) :
    (code.system hvalid).tileSet = code.tileFinset := rfl

@[simp]
theorem system_seed (code : CanonicalTargetCode d) (hvalid : code.Valid) :
    (code.system hvalid).seed = code.decodeSeed := rfl

@[simp]
theorem system_temperature (code : CanonicalTargetCode d)
    (hvalid : code.Valid) :
    (code.system hvalid).temperature = code.temperature := rfl

/-- Packaging is proof-irrelevant: the initialized system depends only on the
code.  Definitional because propositional witnesses are definitionally
irrelevant in Lean. -/
theorem system_proofIrrel (code : CanonicalTargetCode d)
    (hvalid hvalid' : code.Valid) :
    code.system hvalid = code.system hvalid' := rfl

/-- The valid code packaged as a heterogeneous target for the fixed-platform
simulation interfaces.  The label carrier is the canonical finite alphabet
`Fin glueStrengths.length`, so the packing lives in the lowest universe. -/
def packed (code : CanonicalTargetCode d) (hvalid : code.Valid) :
    PackedSystem.{0} d where
  Label := code.Label
  labelDecidableEq := inferInstance
  system := code.system hvalid

@[simp]
theorem packed_Label (code : CanonicalTargetCode d) (hvalid : code.Valid) :
    (code.packed hvalid).Label = code.Label := rfl

@[simp]
theorem packed_system (code : CanonicalTargetCode d) (hvalid : code.Valid) :
    (code.packed hvalid).system = code.system hvalid := rfl

/-- Packing is proof-irrelevant in the validity witness. -/
theorem packed_proofIrrel (code : CanonicalTargetCode d)
    (hvalid hvalid' : code.Valid) :
    code.packed hvalid = code.packed hvalid' := rfl

end CanonicalTargetCode

end Simulation

end Tile


