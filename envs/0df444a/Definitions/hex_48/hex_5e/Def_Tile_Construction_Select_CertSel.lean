-- Prove2me | Definitions.hex_48.hex_5e.Def_Tile_Construction_Select_CertSel
-- name    : Tile_Construction_Select_CertSel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:38:22.365454+00:00
-- url     : https://prove2.me/theorems/485e3d72-0727-4829-837d-954b22ab0447
-- title:
--   Tile.Construction.Select.CertSel
-- statement:
--   A source certificate for the native SELECT choice pass.
--
--   Definition layer of module `Tile.Construction.Select.CertSel` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/CertSel.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_17.hex_6e.Def_Tile_Construction_Select_TakeRealized_grp

set_option autoImplicit false

namespace Tile.Construction.Select.CertSel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

/-- The data needed to carry a certified SELECT pass from its source system to
a joint system: temperature one, source driver obligations, and the receiver
image law on faces outside the exception predicate. -/
structure CertSel
    (T : BFSelectTable)
    (S : System 3 Label)
    (f : PTile → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3)
    (U : System 3 String)
    (X : PTile → Direction 3 → Prop) : Prop where
  temp : U.temperature = 1
  source : T.base.data.driver.Obligations S (selIndex S)
  recv : ∀ t e, ¬ X t e →
    incomingTiles U (f t) (σ e) = (incomingTiles S t e).image f

end Tile.Construction.Select.CertSel


