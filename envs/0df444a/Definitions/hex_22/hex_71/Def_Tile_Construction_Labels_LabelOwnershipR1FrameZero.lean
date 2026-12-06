-- Prove2me | Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
-- name    : Tile_Construction_Labels_LabelOwnershipR1FrameZero
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:16:56.424018+00:00
-- url     : https://prove2.me/theorems/2271ed84-9e6d-4e04-a921-4e75fe57d1ef
-- title:
--   Tile.Construction.Labels.LabelOwnershipR1FrameZero
-- statement:
--   All-frame Z10B source label grammar.
--
--   Definition layer of module `Tile.Construction.Labels.LabelOwnershipR1FrameZero` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/LabelOwnershipR1FrameZero.lean

import Definitions.hex_a5.hex_28.Def_Tile_Construction_FrameZero_Base_grp

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1FrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- A label emitted on a given face by an occurrence of a named source family.
The occurrence is a generator role, not a physical stock row. -/
def Emits (F : Tile.Construction.Family.Family String) (e : Direction 3) (l : String) : Prop :=
  ∃ i : F.Index, F.gen i e = some l

/-- The three source blocks of the installed frame-zero Z10B family. The face
argument is retained, so a label occurring on another face is not admitted. -/
def sourceAllows (e : Direction 3) (l : String) : Prop :=
  Emits Tile.Construction.FrameZero.Seed.family e l ∨
    Emits Tile.Construction.FrameZero.Drop.family e l ∨
      Emits Tile.Construction.FrameZero.Core.coreFamily e l

/-- Physical frame grammar: rotate the queried face back to the source and
suffix exactly one source label. It preserves face-sensitive source roles. -/
def allows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ a : String,
    sourceAllows ((Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow j.val)).symm e) a ∧
      Tile.Construction.Frames.Frozen.label j a = l

end Tile.Construction.Labels.LabelOwnershipR1FrameZero


