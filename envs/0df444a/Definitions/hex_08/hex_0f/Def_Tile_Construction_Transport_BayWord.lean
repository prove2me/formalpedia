-- Prove2me | Definitions.hex_08.hex_0f.Def_Tile_Construction_Transport_BayWord
-- name    : Tile_Construction_Transport_BayWord
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:36:49.985077+00:00
-- url     : https://prove2.me/theorems/080feea1-8deb-44e7-a0f1-6ddb39948bb3
-- title:
--   Tile.Construction.Transport.BayWord
-- statement:
--   W1: the bay word of a dispatch root.
--
--   Definition layer of module `Tile.Construction.Transport.BayWord` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Transport/BayWord.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp

set_option autoImplicit false

namespace Tile.Construction.Transport.BayWord

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage cursorMarks)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Fan.StructuralWord (fanRun fanInit bayBit chainDigits fan_word)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- The FAN word of a root is its phase word after the last phase. -/
theorem fanWord_bits (ρ : Root) :
    ρ.fanWord.bits = true :: bits (render ρ.content (stage ρ.live ρ.chosen.val ρ.content.n
      (ρ.content.n + 1))) := rfl

/-- **W1.** The OUT word of bay `bay`. -/
theorem bayWord_bits (ρ : Root) (bay : Fin 3) (fork :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    (ρ.bayWord bay fork).bits = true :: bits (render { ρ.content with dig := chainDigits bay }
      (stage ρ.live ρ.chosen.val ρ.content.n (ρ.content.n + 1))) := by
  show ((fanRun fanInit ρ.fanWord.bits).1.map (bayBit bay)) = _
  rw [fanWord_bits]
  exact (fan_word _ _).2 bay

/-- FAN finishes on the root word (`live` of the FAN head and gate pieces). -/
theorem fanFinalState_done (ρ : Root) : ρ.fanFinalState = .done := by
  show (fanRun fanInit ρ.fanWord.bits).2 = .done
  rw [fanWord_bits]
  exact (fan_word _ _).1

end Tile.Construction.Transport.BayWord


