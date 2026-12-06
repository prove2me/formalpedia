-- Prove2me | Definitions.hex_f1.hex_ed.Def_Tile_Construction_Origin_Ns_grp
-- name    : Tile_Construction_Origin_Ns_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:46:17.808321+00:00
-- url     : https://prove2.me/theorems/f1ed6cbb-9107-45e6-870e-704df1ae5830
-- title:
--   Origin.Ns and 2 more modules
-- statement:
--   Definition layer of 3 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Origin.FrameZero`, `Tile.Construction.Origin.LabelChars`, `Tile.Construction.Origin.Ns`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Origin/FrameZero.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Origin/LabelChars.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Origin/Ns.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
import Definitions.hex_8c.hex_af.Def_Tile_Construction_Family_OriginELabelCert
import Init.SimpLemmas

-- source: Tile.Construction.Origin.FrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Origin.FrameZero

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- The ORIGIN tag namespace. -/
abbrev wHeads : List String := ["WRITER_ORIGIN_E:"]

/-- The first character exists and is not `W`. -/
def Head (ℓ : String) : Prop := ∃ c, ℓ.toList[0]? = some c ∧ c ≠ 'W'

abbrev FaceHead (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ ℓ => Head ℓ)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Tile.Construction.Origin.FrameZero



end

-- source: Tile.Construction.Origin.LabelChars
section

set_option autoImplicit false

namespace Tile.Construction.Origin.LabelChars

open Lean Elab Command Meta

open Tile.Checker.IndexTree

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

export Tile.Construction.Family.OriginELabelCert (charsTree tmap)

open Tile.Construction.Family.OriginELabelCert (child sub)

variable {α : Type}

/-- Every entry satisfies a Boolean test. -/
def tall (p : α → Bool) : T α → Bool
  | .leaf => true
  | .node _ l v r => tall p l && p v && tall p r

/-- The last character is `]`. -/
def lastOk (l : List Char) : Bool := l.getLast? == some ']'

/-- The test `tall` applies at the root of a tree. -/
def rootOk (p : List Char → Bool) : T (List Char) → Bool
  | .leaf => true
  | .node _ _ v _ => p v

/-- The tree checks: exact sizes, and every character list ends in `]`. -/
noncomputable def charsCheck : Bool :=
  charsTree.wfB && decide (charsTree.size = 17931) && tall lastOk charsTree

/-- The last character is `]`. -/
def LastC (s : String) : Prop := s.toList.getLast? = some ']'

end Tile.Construction.Origin.LabelChars



end

-- source: Tile.Construction.Origin.Ns
section

set_option autoImplicit false

namespace Tile.Construction.Origin.Ns

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Delay.DepositRepairStock

/-- The ORIGIN tag. -/
abbrev W : List String := Tile.Construction.Origin.FrameZero.wHeads

/-- A label in the ORIGIN tag namespace. -/
abbrev WNs (l : String) : Prop := HeadIn W l

/-- The four ORIGIN catalogue families. -/
def Origin : Fam → Prop
  | .originGate _ | .originProbeRace _ | .originRetCd _ | .originSeal _ => True
  | _ => False

section Star

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

end Star

attribute [local irreducible] E N starInventory Tile.Construction.Family.Inventory.stock

end Tile.Construction.Origin.Ns



end


