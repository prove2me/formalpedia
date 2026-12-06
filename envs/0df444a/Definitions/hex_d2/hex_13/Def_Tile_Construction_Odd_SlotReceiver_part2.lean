-- Prove2me | Definitions.hex_d2.hex_13.Def_Tile_Construction_Odd_SlotReceiver_part2
-- name    : Tile_Construction_Odd_SlotReceiver_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:34:49.619338+00:00
-- url     : https://prove2.me/theorems/d213cab2-3235-47a6-bed2-9959bcb756d8
-- title:
--   Tile.Construction.Odd.SlotReceiver (part 2)
-- statement:
--   The original odd all-slot receiving fibre.  Source rows, original.
--
--   Part 2 of the definition layer of module `Tile.Construction.Odd.SlotReceiver` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Odd/SlotReceiver.lean

import Definitions.hex_14.hex_32.Def_Tile_Construction_Odd_SlotReceiver

set_option autoImplicit false

namespace Tile.Construction.Odd.SlotReceiver

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

namespace Grammar

open Tile.Checker.CBPDescriptor

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

open Tile.Construction.Select.StoreSpelling

end Grammar

section NativeForm

open Tile.Construction.Select.SpellInj

end NativeForm

namespace Grammar

open Tile.Checker.CBPDescriptor Tile.Construction.Select.StoreSpelling

theorem original_even_parity_block6 : EvenTree evenTemplatesDescBlock6 := by
  simp only [evenTemplatesDescBlock6,EvenTree,true_and,and_true]
  repeat' apply And.intro
  all_goals first | exact even_store _ | exact even_nonStore_auto _ _ _ _ (by decide +kernel) (fun _ => by rfl)

theorem original_even_parity_block7 : EvenTree evenTemplatesDescBlock7 := by
  simp only [evenTemplatesDescBlock7,EvenTree,true_and,and_true]
  repeat' apply And.intro
  all_goals first | exact even_store _ | exact even_nonStore_auto _ _ _ _ (by decide +kernel) (fun _ => by rfl)

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

end Grammar

end Tile.Construction.Odd.SlotReceiver


