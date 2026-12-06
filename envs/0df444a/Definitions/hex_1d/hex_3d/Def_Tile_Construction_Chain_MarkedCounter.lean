-- Prove2me | Definitions.hex_1d.hex_3d.Def_Tile_Construction_Chain_MarkedCounter
-- name    : Tile_Construction_Chain_MarkedCounter
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:12:45.204788+00:00
-- url     : https://prove2.me/theorems/1d3d2b0c-48e6-40d9-8dd8-0d8ee2824f84
-- title:
--   Tile.Construction.Chain.MarkedCounter
-- statement:
--   Round 3, logical core item 2: the counter kernel on a marked field.
--
--   Definition layer of module `Tile.Construction.Chain.MarkedCounter` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/MarkedCounter.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/


set_option autoImplicit false

namespace Tile.Construction.Chain.MarkedCounter

/-- A stage counter: its digit pairs `(b, a)` (pristine, working), least significant first. -/
abbrev Stage := List (Bool × Bool)

namespace V2

/-- The mode carried by a TRAVEL key (ROUND3 修订 4): `dec` — the starred counter is known to be
positive and this pass decrements it; `term` — it is known to be zero and this pass is the
stage's terminal pass. (`trv.py` start states `D`, `T`.) -/
inductive Mode
  | dec
  | term
  deriving DecidableEq, Repr

end V2

end Tile.Construction.Chain.MarkedCounter


