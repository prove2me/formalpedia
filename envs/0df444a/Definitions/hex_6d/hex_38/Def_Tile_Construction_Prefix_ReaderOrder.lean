-- Prove2me | Definitions.hex_6d.hex_38.Def_Tile_Construction_Prefix_ReaderOrder
-- name    : Tile_Construction_Prefix_ReaderOrder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:14:24.511046+00:00
-- url     : https://prove2.me/theorems/6d383689-79bd-4b24-9fe2-3f13dac34cba
-- title:
--   Tile.Construction.Prefix.ReaderOrder
-- statement:
--   The existing Q6SER driver order check, independent of station routes. -/.
--
--   Definition layer of module `Tile.Construction.Prefix.ReaderOrder` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderOrder.lean

import Definitions.hex_48.hex_82.Def_Tile_Construction_Prefix_ReaderTemplatesCore

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

/-- **The order facts hold at every station.** -/
theorem qorderOK_all (s : QState) : ∀ b, qorderOK s b = true := by
  cases s <;> intro b <;> cases b <;> decide

end Tile.Construction.Prefix.Q6serGen


