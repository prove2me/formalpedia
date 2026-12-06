-- Prove2me | Definitions.hex_1f.hex_21.Def_Tile_ATAM_Binding
-- name    : Tile_ATAM_Binding
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:17:57.363485+00:00
-- url     : https://prove2.me/theorems/1f21c22f-8984-4fce-9e9a-253c631acb5f
-- title:
--   Tile.ATAM.Binding
-- statement:
--   Positive bonds and the binding graph.
--
--   Definition layer of module `Tile.ATAM.Binding` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Binding.lean

import Definitions.hex_a0.hex_ee.Def_Tile_ATAM_LocalAttachment
import Definitions.hex_c1.hex_f9.Def_Tile_Geometry_Face

namespace Tile

namespace ATAM

/-- Strength across an oriented face in a raw assembly, or zero unless both
endpoint cells are occupied. -/
def faceStrength {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (f : Geometry.Face d) : ℕ :=
  match assembly f.cell, assembly f.neighbor with
  | some tile, some neighbor => bondStrength law tile neighbor f.direction
  | _, _ => 0

/-- An oriented face carries a positive binding-graph edge. -/
def PositiveBond {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (f : Geometry.Face d) : Prop :=
  0 < faceStrength law assembly f

/-- Two cells are related by the undirected positive binding graph. -/
def Bonded {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p q : Geometry.Position d) : Prop :=
  ∃ f : Geometry.Face d,
    f.cell = p ∧ f.neighbor = q ∧ PositiveBond law assembly f

/-- Reversing an oriented face preserves its physical bond strength. -/
@[simp]
theorem faceStrength_mate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (f : Geometry.Face d) :
    faceStrength law assembly f.mate = faceStrength law assembly f := by
  cases hcell : assembly f.cell with
  | none => simp [faceStrength, hcell]
  | some tile =>
      cases hneighbor : assembly f.neighbor with
      | none => simp [faceStrength, hcell, hneighbor]
      | some neighbor =>
          simpa [faceStrength, hcell, hneighbor] using
            bondStrength_reverse law tile neighbor f.direction

@[simp]
theorem positiveBond_mate_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (f : Geometry.Face d) :
    PositiveBond law assembly f.mate ↔ PositiveBond law assembly f := by
  simp [PositiveBond]

/-- The new bond viewed from a freshly placed tile is exactly the corresponding
local attachment summand. -/
theorem faceStrength_place_at {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) :
    faceStrength law (assembly.place p tile) (Geometry.Face.based p e) =
      contribution law assembly p tile e := by
  have hne : Geometry.Position.translate e.step p ≠ p :=
    (Geometry.Adjacent.ne (Geometry.Adjacent.of_step p e)).symm
  cases hneighbor : assembly (Geometry.Position.translate e.step p) <;>
    simp [faceStrength, contribution, Configuration.place, hne, hneighbor]

/-- The mate orientation of a new incident bond has the same attachment
summand. -/
theorem faceStrength_place_mate_at {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) :
    faceStrength law (assembly.place p tile) (Geometry.Face.based p e).mate =
      contribution law assembly p tile e := by
  rw [faceStrength_mate]
  exact faceStrength_place_at law assembly p tile e

/-- Placing elsewhere preserves the strength of an old face. -/
theorem faceStrength_place_of_away {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (f : Geometry.Face d) (hcell : f.cell ≠ p) (hneighbor : f.neighbor ≠ p) :
    faceStrength law (assembly.place p tile) f =
      faceStrength law assembly f := by
  simp [faceStrength, Configuration.place, hcell, hneighbor]

/-- A positive local summand supplies an actually occupied neighboring tile. -/
theorem exists_neighbor_of_contribution_pos {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    {e : Geometry.Direction d}
    (h : 0 < contribution law assembly p tile e) :
    ∃ neighbor,
      assembly (Geometry.Position.translate e.step p) = some neighbor := by
  unfold contribution at h
  cases hneighbor : assembly (Geometry.Position.translate e.step p) with
  | none => simp [hneighbor] at h
  | some neighbor => exact ⟨neighbor, rfl⟩

/-- A positive face strength certifies occupancy of its owning cell. -/
theorem exists_cell_tile_of_positiveBond {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {f : Geometry.Face d} (h : PositiveBond law assembly f) :
    ∃ tile, assembly f.cell = some tile := by
  unfold PositiveBond faceStrength at h
  cases hcell : assembly f.cell with
  | none => simp [hcell] at h
  | some tile => exact ⟨tile, rfl⟩

/-- A positive face strength certifies occupancy of the neighboring cell. -/
theorem exists_neighbor_tile_of_positiveBond {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {f : Geometry.Face d} (h : PositiveBond law assembly f) :
    ∃ tile, assembly f.neighbor = some tile := by
  have hmate : PositiveBond law assembly f.mate :=
    (positiveBond_mate_iff law assembly f).mpr h
  simpa using exists_cell_tile_of_positiveBond hmate

/-- Extending a configuration preserves every positive bond already present.
This is the monotonicity law needed to transport old binding paths through an
irreversible assembly sequence. -/
theorem PositiveBond.mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {f : Geometry.Face d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hpositive : PositiveBond law small f) :
    PositiveBond law large f := by
  rcases exists_cell_tile_of_positiveBond hpositive with ⟨tile, hcell⟩
  rcases exists_neighbor_tile_of_positiveBond hpositive with
    ⟨neighbor, hneighbor⟩
  have hcell' : large f.cell = some tile := hsub f.cell tile hcell
  have hneighbor' : large f.neighbor = some neighbor :=
    hsub f.neighbor neighbor hneighbor
  simpa [PositiveBond, faceStrength, hcell, hneighbor, hcell', hneighbor'] using
    hpositive

/-- Extending a configuration preserves the exact weight of every old
positive bond, not merely its positivity.  Both endpoint tile values are
immutable under subconfiguration extension. -/
theorem faceStrength_eq_of_subconfiguration_of_positiveBond
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {f : Geometry.Face d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hpositive : PositiveBond law small f) :
    faceStrength law large f = faceStrength law small f := by
  rcases exists_cell_tile_of_positiveBond hpositive with ⟨tile, hcell⟩
  rcases exists_neighbor_tile_of_positiveBond hpositive with
    ⟨neighbor, hneighbor⟩
  have hcell' : large f.cell = some tile := hsub f.cell tile hcell
  have hneighbor' : large f.neighbor = some neighbor :=
    hsub f.neighbor neighbor hneighbor
  simp [faceStrength, hcell, hneighbor, hcell', hneighbor']

/-- An old positive bond avoids a location that was vacant in the old
configuration. -/
theorem positiveBond_endpoints_ne_of_vacant {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {f : Geometry.Face d} {p : Geometry.Position d}
    (hpositive : PositiveBond law assembly f)
    (hfree : Configuration.Vacant assembly p) :
    f.cell ≠ p ∧ f.neighbor ≠ p := by
  constructor
  · intro h
    rcases exists_cell_tile_of_positiveBond hpositive with ⟨tile, htile⟩
    rw [h] at htile
    rw [hfree] at htile
    contradiction
  · intro h
    rcases exists_neighbor_tile_of_positiveBond hpositive with ⟨tile, htile⟩
    rw [h] at htile
    rw [hfree] at htile
    contradiction

/-- A fresh placement leaves every pre-existing positive bond unchanged. -/
theorem faceStrength_place_of_positiveBond {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (f : Geometry.Face d) (hpositive : PositiveBond law assembly f)
    (hfree : Configuration.Vacant assembly p) :
    faceStrength law (assembly.place p tile) f = faceStrength law assembly f := by
  rcases positiveBond_endpoints_ne_of_vacant hpositive hfree with
    ⟨hcell, hneighbor⟩
  exact faceStrength_place_of_away law assembly p tile f hcell hneighbor

end ATAM

end Tile


