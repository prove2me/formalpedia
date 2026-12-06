-- Prove2me | Definitions.hex_91.hex_e0.Def_Tile_Construction_Head_EvenTemplates
-- name    : Tile_Construction_Head_EvenTemplates
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:47:12.660629+00:00
-- url     : https://prove2.me/theorems/91e02df4-ce59-5d93-bf5f-650c8d4abe41
-- title:
--   Tile.Construction.Head.EvenTemplates
-- statement:
--   The parity-specific crossing templates, isolated for `Tile.Construction.Model.Witness`.
--
--   Definition layer of module `Tile.Construction.Head.EvenTemplates` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenTemplates.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c7.hex_02.Def_Tile_Construction_Chain_CrossSplit

set_option autoImplicit false

namespace Tile.Construction.Head.EvenTemplates

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz Site PassTemplates)

/-- The three final TDN passes. -/
def IsFinal (s : Site) (i : ℤ) : Prop :=
  (s = .c0tdn ∧ i = 11) ∨ (s = .c1tdn ∧ i = 8) ∨ (s = .c3tdn ∧ i = 2)

/-- **Even TDN cells**: the leg-local positions of the TDN position schedule at parity
`e` over a word of the R5 length (the cells of every pass `TDN.(j+1)` of parity `e`:
`tdnEven_iff_fullSched`, module `R5TdnNumericBridge`). -/
def tdnEven (n : ℕ) : Set Pt :=
  {v | ∃ (bb : Bool) (w : List Bool) (u : Position 3), (w.length : ℤ) + 1 = Lz n ∧
      ∃ q ∈ Tile.Construction.Passes.Tdn.KPass.fullCells false bb w u,
        v = Tile.Construction.Chain.TdnBox.legLocal w u q}

/-- **The parity-specific crossing templates**: `passTemplates n`, except that
the three final TDN passes keep only even (`e`) TDN cells. -/
def evenTemplates (n : ℕ) : PassTemplates n where
  cells s i := {u | u ∈ (Tile.Construction.Chain.CrossSplit.passTemplates n).cells s i ∧
    (IsFinal s i → u ∈ tdnEven n)}
  box s i u hu := (Tile.Construction.Chain.CrossSplit.passTemplates n).box s i u hu.1

end Tile.Construction.Head.EvenTemplates


