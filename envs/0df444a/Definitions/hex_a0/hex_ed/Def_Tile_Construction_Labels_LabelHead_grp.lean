-- Prove2me | Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
-- name    : Tile_Construction_Labels_LabelHead_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:31:21.664704+00:00
-- url     : https://prove2.me/theorems/a0ed39fc-eb5a-5df2-807e-13432b734b60
-- title:
--   Labels.LabelHead and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Labels.LabelOwnershipR1DRP`, `Tile.Construction.Labels.LabelOwnershipR1F`, `Tile.Construction.Labels.LabelOwnershipCBP`, `Tile.Construction.Labels.LabelHead`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/LabelOwnershipR1DRP.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/LabelOwnershipR1F.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/LabelOwnershipCBP.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/LabelHead.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_44.hex_9c.Def_Tile_Construction_Take_LastClosed
import Definitions.hex_82.hex_65.Def_Tile_Construction_Labels_SelExhaustion

-- source: Tile.Construction.Labels.LabelOwnershipR1DRP
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1DRP

open Tile.ATAM Tile.Geometry

/-- A source-facing DRP port is emitted by a retained source role or by the D1
replacement head. The queried direction remains part of the relation. -/
def sourceAllows (e : Direction 3) (s : String) : Prop :=
  (∃ i : Tile.Construction.Labels.DRPString.SourceRole,
    Tile.Construction.Labels.DRPString.keepRaw i ∧ Tile.Construction.Labels.DRPString.rawGen i e =
        some s) ∨
  Tile.Construction.Labels.DRPString.repairedHead e = some s

/-- A physical frame transports the source-facing role grammar by its inverse
rotation and String suffix. Shared source labels remain allowed. -/
def allows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ s : String,
    sourceAllows
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) s ∧
    Tile.Construction.Frames.Frozen.label j s = l

end Tile.Construction.Labels.LabelOwnershipR1DRP



end

-- source: Tile.Construction.Labels.LabelOwnershipR1F
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1F

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.F0TaggedCore

/-- A common-alphabet port emitted by one of the five source component
generators on the specified frame-zero face. -/
def sourceAllows (d : Direction 3) (g : FGlue) : Prop :=
  (((((∃ i : Tile.Construction.Travel.TrvFamily.trvFamily.Index,
      ∃ s : String, Tile.Construction.Travel.TrvFamily.trvFamily.gen i d = some s ∧
        g = Tile.Construction.Family.FrameAction.tag0 String s) ∨
    (∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
      ∃ a : Tile.Construction.Passes.Delay.Core.Label,
        Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
        g = Tile.Construction.Family.F0DelayTagged.taggedSpell a)) ∨
    (∃ i : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.Index,
      ∃ s : String, Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i d = some s ∧
        g = Tile.Construction.Family.FrameAction.tag0 String s)) ∨
    (∃ i : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.Index,
      ∃ s : String, Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i d = some s ∧
        g = Tile.Construction.Family.FrameAction.tag0 String s)) ∨
    (∃ i : Tile.Construction.Family.F0Tdn.componentFamily.Index,
      ∃ s : String, Tile.Construction.Family.F0Tdn.componentFamily.gen i d = some s ∧
        g = Tile.Construction.Family.FrameAction.tag0 String s))

/-- The exact installed F-family grammar in outer frame `j`, including
direction rotation, label-tag addition, and String rendering. -/
def baseAllows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ g : FGlue,
    sourceAllows (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) g ∧
    render ((Tile.Construction.Family.FrameAction.standard String).rotLabel j g) = l

/-- Installed ownership includes the original five component grammars and,
only at odd frames, a face of an explicitly transformed TDN.12/e source role. -/
def allows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  baseAllows j e l ∨
    ((j = 1 ∨ j = 3) ∧ ∃ r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole,
      Tile.Construction.Family.F0.seedRuntimeImage j
        (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) e = some l)

end Tile.Construction.Labels.LabelOwnershipR1F



end

-- source: Tile.Construction.Labels.LabelOwnershipCBP
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipCBP

open Tile.ATAM Tile.Geometry

def stationAllows (side : Fin 4) (e : Direction 3) (s : String) : Prop :=
  ∃ i : (Tile.Construction.Passes.Cbp.Elbow.cbp side).Index,
    ∃ l : Bool × Tile.Construction.Select.Select.Label,
      (Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e = some l ∧
      Tile.Construction.Family.SelectSpelling.spell side l = s

def nativeAllows (side : Fin 4) (e : Direction 3) (s : String) : Prop :=
  stationAllows side e s ∨
    Tile.Construction.Family.SelectKeyedRoute.baseAllows side e s

def allows (side : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ s, nativeAllows side
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side).val)).symm e) s ∧
    Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        s = l

end Tile.Construction.Labels.LabelOwnershipCBP



end

-- source: Tile.Construction.Labels.LabelHead
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelHead

open Tile.ATAM Tile.Geometry

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

/-- A literal prefix-incomparable with every side's store head. -/
def StoreSep (p : String) : Prop :=
  ∀ i : Fin 4, ¬ p.toList <+: (Tile.Construction.Take.LastClosed.storeHead i).toList ∧
    ¬ (Tile.Construction.Take.LastClosed.storeHead i).toList <+: p.toList

/-- Not a store label: one of the BF stems, or a direct store-head separation. -/
def NB (l : String) : Prop :=
  Tile.Construction.Labels.BFNamespaceCensus.Stem l ∨
      Tile.Construction.Labels.SelExhaustion.BStem l ∨
    ∃ p rest, StoreSep p ∧ l = p ++ rest

/-- Not a SEED bond. -/
def NS (l : String) : Prop := Tile.Construction.Seed.RootedNative.Stem l

/-- A foreign label. -/
def Fg (l : String) : Prop := NB l ∧ NS l

/-- Every present face label of a tile is foreign. -/
def FgTile (t : TileType 3 (GluePort String)) : Prop :=
  ∀ e l, t e = some l → Fg l

/-- Every tile of a placed list is foreign. -/
def FgMoves (xs : List (Position 3 × TileType 3 (GluePort String))) : Prop :=
  ∀ m ∈ xs, FgTile m.2

end Tile.Construction.Labels.LabelHead



end


