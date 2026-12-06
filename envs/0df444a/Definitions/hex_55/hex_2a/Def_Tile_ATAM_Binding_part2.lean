-- Prove2me | Definitions.hex_55.hex_2a.Def_Tile_ATAM_Binding_part2
-- name    : Tile_ATAM_Binding_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:04:41.865631+00:00
-- url     : https://prove2.me/theorems/552aab15-3ddb-49d3-a1fc-8e4d5fa62254
-- title:
--   Tile.ATAM.Binding (part 2)
-- statement:
--   Positive bonds and the binding graph.
--
--   Second part of the definition layer of module `Tile.ATAM.Binding` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_ATAM_Binding`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/Binding.lean

import Definitions.hex_1f.hex_21.Def_Tile_ATAM_Binding
import Definitions.hex_7f.hex_94.Def_Tile_ATAM_LocalAttachment_part2
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace Tile

namespace ATAM

/-- Positive bonding is symmetric. -/
theorem Bonded.symm {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p q : Geometry.Position d} (h : Bonded law assembly p q) :
    Bonded law assembly q p := by
  rcases h with ⟨f, rfl, rfl, hpositive⟩
  exact ⟨f.mate, rfl, by simp, (positiveBond_mate_iff law assembly f).mpr hpositive⟩

/-- Every binding edge is a grid edge, but the converse need not hold. -/
theorem Bonded.adjacent {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p q : Geometry.Position d} (h : Bonded law assembly p q) :
    Geometry.Adjacent p q := by
  rcases h with ⟨f, rfl, rfl, _⟩
  exact ⟨f.direction, rfl⟩

/-- In the standard glue model, a positive face has one common nonblank glue
identity on its two endpoint ports. -/
theorem exists_label_of_positiveBond {d : ℕ} {Label : Type*}
    [DecidableEq Label] (glue : GluePhysics Label)
    (assembly : RawAssembly d (GluePort Label)) (f : Geometry.Face d)
    (hpositive : PositiveBond glue.interactionLaw assembly f) :
    ∃ tile neighbor label,
      assembly f.cell = some tile ∧
        assembly f.neighbor = some neighbor ∧
          tile f.direction = some label ∧
            neighbor f.direction.opposite = some label ∧
              0 < glue.strength label := by
  unfold PositiveBond faceStrength at hpositive
  cases hcell : assembly f.cell with
  | none => simp [hcell] at hpositive
  | some tile =>
      cases hneighbor : assembly f.neighbor with
      | none => simp [hcell, hneighbor] at hpositive
      | some neighbor =>
          have hbond : 0 < glue.bond
              (tile f.direction) (neighbor f.direction.opposite) := by
            rw [hcell, hneighbor] at hpositive
            exact hpositive
          have hports := (glue.bond_pos_iff
            (tile f.direction) (neighbor f.direction.opposite)).mp hbond
          rcases hports with ⟨label, htile, hneighborPort, hstrength⟩
          exact ⟨tile, neighbor, label, rfl, rfl,
            htile, hneighborPort, hstrength⟩

end ATAM

end Tile


