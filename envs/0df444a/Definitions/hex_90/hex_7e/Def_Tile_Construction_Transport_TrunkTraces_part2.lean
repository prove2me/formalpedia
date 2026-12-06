-- Prove2me | Definitions.hex_90.hex_7e.Def_Tile_Construction_Transport_TrunkTraces_part2
-- name    : Tile_Construction_Transport_TrunkTraces_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:32:24.465175+00:00
-- url     : https://prove2.me/theorems/907eaeb9-e86c-53ca-b9dc-96ac31e7e078
-- title:
--   Tile.Construction.Transport.TrunkTraces (part 2)
-- statement:
--   The ALIGN/PACE column traces and exits of a dispatch root (transport proof §2.4, item 2).
--
--   Part 2 of the definition layer of module `Tile.Construction.Transport.TrunkTraces` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names. It imports the statement(s) of `Tile_Construction_Transport_TrunkTraces_phase_run`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Transport/TrunkTraces.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Theorems.hex_1b.hex_a5.Thm_Tile_Construction_Transport_TrunkTraces_phase_run

set_option autoImplicit false

namespace Tile.Construction.Transport.TrunkTraces

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.PrefixEffect (SameMachine lift lift_cons lift_nil lift_append bitsF_eq_lift pick_false)

open Tile.Construction.Select.TraceTable (Rec recTree keyT optsT TreeOK keyT_eq optsT_eq)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece PieceJoin)

section Generic

variable {σ : Type} [DecidableEq σ]

end Generic

open Tile.Construction.Align.Chain (sideTable phaseT)

section Columns

variable {side : Fin 4} {odd : Bool} {D : Data}

end Columns

section Root

variable (root : Root)

/-- **The column trace** of column `c` of phase `phase` of a root. -/
def phaseTrace (phase : Fin (root.content.n + 1)) (c : Fin (root.phaseWord phase.val).bits.length) :
    CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits c :=
  scanColumn (sideTable_machine _ _) _ _ (phase_run root phase) c

/-- **The exit** of phase `phase` of a root, with the phase key. -/
def phaseExit (phase : Fin (root.content.n + 1)) :
    CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val) :=
  scanExit (sideTable_machine _ _) _ _ (phase_run root phase) (phaseWord_pos root phase.val)
    (root.phaseKey phase.val) (phase_facts root phase).2

end Root

end Tile.Construction.Transport.TrunkTraces


