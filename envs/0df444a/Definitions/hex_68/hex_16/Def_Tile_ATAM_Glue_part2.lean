-- Prove2me | Definitions.hex_68.hex_16.Def_Tile_ATAM_Glue_part2
-- name    : Tile_ATAM_Glue_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:00:17.224282+00:00
-- url     : https://prove2.me/theorems/68162402-a54a-4c48-a30c-ff6db737046a
-- title:
--   Tile.ATAM.Glue (part 2)
-- statement:
--   Standard aTAM glue physics.
--
--   Second part of the definition layer of module `Tile.ATAM.Glue` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_ATAM_Glue`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/Glue.lean

import Definitions.hex_b5.hex_db.Def_Tile_ATAM_Glue
import Mathlib.Data.Nat.Basic

namespace Tile

namespace ATAM

namespace GluePhysics

theorem bond_mismatch {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) {a b : Label} (h : a ≠ b) :
    G.bond (some a) (some b) = 0 := by
  simp [bond, h]

/-- Positive standard-glue interaction exposes one common nonblank identity
of positive system strength. -/
theorem bond_pos_iff {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a b : GluePort Label) :
    0 < G.bond a b ↔
      ∃ label, a = some label ∧ b = some label ∧ 0 < G.strength label := by
  cases a with
  | none => simp
  | some left =>
      cases b with
      | none => simp
      | some right =>
          by_cases h : left = right
          · subst right
            simp [bond]
          · simp [bond, h, Ne.symm h]

end GluePhysics

end ATAM

end Tile


