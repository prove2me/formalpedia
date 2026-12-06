-- Prove2me | Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
-- name    : Tile_Construction_Passes_Tdn_RouteRegistration_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:09:51.818055+00:00
-- url     : https://prove2.me/theorems/27c48b82-cfa4-5876-b897-e8c41942d080
-- title:
--   Passes.Tdn.RouteRegistration and 19 more modules
-- statement:
--   Definition layer of 20 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Tdn.InternalStationReceiver`, `Tile.Construction.Passes.Tdn.Lo3NonF`, `Tile.Construction.Passes.Delay.DepositFBoundary`, `Tile.Construction.Passes.Delay.DepositRepairInternal`, `Tile.Construction.Passes.Cbp.TakeExclusion`, `Tile.Construction.Passes.Delay.DepositTravelQueries`, `Tile.Construction.Passes.Out.PresenterParentSafe`, `Tile.Construction.Passes.Tdm.StationRegistration`, `Tile.Construction.Passes.Tdm.TdnConsistent`, `Tile.Construction.Passes.Fan.Links`, `Tile.Construction.Passes.Tdm.StationParents`, `Tile.Construction.Passes.Delay.Generation`, `Tile.Construction.Passes.Delay.ContinuationSeams`, `Tile.Construction.Passes.Out.OutgoingParity`, `Tile.Construction.Passes.Delay.NewRegistration`, `Tile.Construction.Passes.Delay.GenerationAncestry`, `Tile.Construction.Passes.Fan.OutgoingExitCapCover`, `Tile.Construction.Passes.Tdn.IncomingExitCap`, `Tile.Construction.Passes.Out.OutgoingPassWriters`, `Tile.Construction.Passes.Tdn.RouteRegistration`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/InternalStationReceiver.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/Lo3NonF.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositFBoundary.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositRepairInternal.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/TakeExclusion.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositTravelQueries.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/PresenterParentSafe.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/StationRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/TdnConsistent.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/Links.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/StationParents.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Generation.lean and 8 more modules

import Definitions.hex_c1.hex_50.Def_Tile_Construction_Passes_Tdm_RouteRegistration
import Definitions.hex_97.hex_83.Def_Tile_Construction_Chain_LiftOutBox
import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
import Definitions.hex_ff.hex_d1.Def_Tile_Construction_Passes_Delay_HeadGeometry
import Definitions.hex_c7.hex_d8.Def_Tile_Construction_Passes_Fup_Links
import Definitions.hex_da.hex_6a.Def_Tile_Construction_Passes_Fan_J

-- source: Tile.Construction.Passes.Tdn.InternalStationReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag spellG spellN entsN)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

open Tile.Construction.Probe.SpellFaithful3 (CanonN)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

def sourceContext : GLab → Tile.Construction.Passes.Tdn.Core.Pass × Bool
  | .rdr j p _ | .prv j p _ _ => (j,p)

namespace StationNamespace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

/-- The original station constructor heads, refined only through the
source TDN state/key field.  Indices, bits, modes and remaining fields
stay symbolic; this is a spelling grammar, not a stock enumeration. -/
def heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kTDN.",
   "c43-r1-north[north17[base,lo[o,o:kTDN.",
   "c43-r1-north[north17[base,ln[e,e:kTDN.",
   "c43-r1-north[north17[base,ln[o,o:kTDN.",
   "c43-r1-north[north17[base,bi[e,e:kTDN.",
   "c43-r1-north[north17[base,bi[o,o:kTDN.",
   "c43-r1-north[north17[base,cp[e,e:kTDN.",
   "c43-r1-north[north17[base,cp[o,o:kTDN.",
   "c43-r1-north[north17[base,branch[e,e:kTDN.",
   "c43-r1-north[north17[base,branch[o,o:kTDN.",
   "c43-r1-north[north17[base,q[e,e:kTDN.",
   "c43-r1-north[north17[base,q[o,o:kTDN.",
   "c43-r1-north[north17[base,d[e,e:kTDN.",
   "c43-r1-north[north17[base,d[o,o:kTDN.",
   "c43-r1-north[north17[base,sa[e,e:kTDN.",
   "c43-r1-north[north17[base,sa[o,o:kTDN.",
   "c43-r1-north[north17[base,store[e,e:kTDN.",
   "c43-r1-north[north17[base,store[o,o:kTDN.",
   "c43-r1-north[north17[base,np[e,e:kTDN.",
   "c43-r1-north[north17[base,np[o,o:kTDN.",
   "c43-r1-north[north17[base,even-jog[e,e:kTDN.",
   "c43-r1-north[north17[base,even-jog[o,o:kTDN.",
   "c43-r1-north[north17[base,even-drop[e,e:kTDN.",
   "c43-r1-north[north17[base,even-drop[o,o:kTDN.",
   "c43-r1-north[north17[base,odd-repair[e,e:kTDN.",
   "c43-r1-north[north17[base,odd-repair[o,o:kTDN.",
   "c43-r1-north[north17[base,return[e,e:kTDN.",
   "c43-r1-north[north17[base,return[o,o:kTDN.",
   "c43-r1-north[north17[bridge,e,e:kTDN.",
   "c43-r1-north[north17[bridge,o,o:kTDN.",
   "c43-r1-guide-in[e,TDN.",
   "c43-r1-guide-in[o,TDN.",
   "c43-r1-edge[guide,e,TDN.",
   "c43-r1-edge[guide,o,TDN.",
   "c43-r1-guide-fork[e,TDN.",
   "c43-r1-guide-fork[o,TDN.",
   "c43-r1-shear[tdn,"]

/-- The heads by their grammar (`Tile.Construction.Passes.Tdm.StationHeadGrammar.heads`), as
character lists. -/
def headsL : List (List Char) := Tile.Construction.Passes.Tdm.StationHeadGrammar.heads "TDN" "tdn"
    false

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL)

abbrev Ns (s : String) : Prop := HeadIn heads s

/-- A checked separating literal stem, stable under the original renderer. -/
def Away (l : String) : Prop := ∃ p rest, SepL headsL p ∧ l = p ++ rest

abbrev FaceAway (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ l => Away l)

namespace Z10B

end Z10B

end StationNamespace

namespace SourceAlphabet

def NoT (s : String) : Prop := 'T' ∉ s.toList

instance (s : String) : Decidable (NoT s) :=
  inferInstanceAs (Decidable ('T' ∉ s.toList))

end SourceAlphabet

namespace DelayFields

end DelayFields

end Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver



end

-- source: Tile.Construction.Passes.Tdn.Lo3NonF
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.Lo3NonF

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

/-- The original LO3 prefix stops before the arbitrary pass number. -/
def lo3Head (p : Bool) : String :=
  if p then "c43-r1-north[north17[base,lo[o,o:kTDN."
  else "c43-r1-north[north17[base,lo[e,e:kTDN."

def heads : List String := [lo3Head false, lo3Head true]

abbrev Ns (l : String) : Prop := HeadIn heads l

/-- Internal source prefix certificate, stable under actual suffixing. -/
def Away (l : String) : Prop :=
  ∃ s rest, Sep s heads ∧ l = s ++ rest

abbrev FaceAway (F : Tile.Construction.Family.Family String) : Prop :=
  F.FaceLabelsIn (fun _ l => Away l)

namespace Z10B

end Z10B

end Tile.Construction.Passes.Tdn.Lo3NonF



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

/-- Query exclusion on every source face, and TRAVEL-gate exclusion only
on the downward receiver face. All physical query/source frames are retained. -/
def BoundarySafe (e : Direction 3) (s : String) : Prop :=
  (∀ (q : Query) (j k : Fin 4), framedQuery q j ≠ Tile.Construction.Labels.SourceSpell.frame s k) ∧
  (e = zm → ∀ (μ : Mode) (p : Parity) (j k : Fin 4),
    Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase μ
        p,j) ≠ Tile.Construction.Labels.SourceSpell.frame s k)

def FaceIn (P : Direction 3 → String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ (e : Direction 3) (s : String), t e = some s → P e s

def MovesIn (P : Direction 3 → String → Prop) (xs :
    List Tile.Construction.Passes.Lift.Lft1Shear.Move) : Prop :=
  ∀ m ∈ xs, FaceIn P m.2

def OtherDly : Tile.Construction.Passes.Delay.Core.Label → Prop
  | .north .. | .guide .. | .excursion .. | .west .. => True
  | .route _ _ _ .tailFork | .route _ _ _ (.excursionEdge _) => False
  | .route .. => True
  | _ => False

def dlyRenderedTile (j : Fin 4) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    PhysicalTile 3 String := Tile.Construction.Passes.Delay.DepositRepairStock.renderTile j
      (GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.taggedSpell t)

def dlyComponent (j : Fin 4) : Tile.Construction.Family.Family String :=
  (Tile.Construction.Family.F0Four.dlyTagged.frame (Tile.Construction.Family.FrameAction.standard
      String) j).lift
    Tile.Construction.Family.F0TaggedCore.render

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

noncomputable def newFibre (e : Direction 3) (g : GluePort String) :
    Finset (PhysicalTile 3 String) := N.filter fun t => t e = g

def firstIndex (a : Params) : Fin (newPoints a).length :=
  ⟨0,by obtain ⟨rest,hr⟩ := newPoints_start a; simp only [hr,List.length_cons]; omega⟩

theorem renderTile_face (j : Fin 4) (t : PhysicalTile 3 (String × Fin 4)) (e : Direction 3) :
    renderTile j t e = (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm
        e)).map
      (fun g => Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j g)) := by
  simp only
      [renderTile,GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
      Option.map_map]
  rfl

theorem serialPort_input {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) : serialPort din input out din = some input := by
  simp only [serialPort,ite_true]

/-- The forward face of a proper internal edge of the actual source walk. -/
def internalOut (a : Params) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) : Direction 3 :=
  Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i)
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) ⟨i.val+1,hi⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Cbp.TakeExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakeExclusion

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead

/-- Every present face label of a tile is not a SEED bond. -/
def NSTile (t : TileType 3 (GluePort String)) : Prop := ∀ e l, t e = some l → NS l

end Tile.Construction.Passes.Cbp.TakeExclusion



end

-- source: Tile.Construction.Passes.Delay.DepositTravelQueries
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelQueries

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Travel.TrvRoute

def QueryFree (s : String) : Prop :=
  ∀ (q : Query) (r j : Fin 4), framedQuery q r ≠ Tile.Construction.Labels.SourceSpell.frame s j

abbrev QueryTile (t : PhysicalTile 3 String) : Prop := FaceIn (fun _ => QueryFree) t

abbrev QueryPiece (xs : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  MovesIn (fun _ => QueryFree) xs

end Tile.Construction.Passes.Delay.DepositTravelQueries



end

-- source: Tile.Construction.Passes.Out.PresenterParentSafe
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PresenterParentSafe

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure)

open Tile.Construction.Family.AlphabetPresenter (NP.Stem NP.Sep)

section Drop

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.Spelling

/-- An optional label is `none` or port-separated. -/
def OK (o : Option String) : Prop := ∀ ℓ, o = some ℓ → NP.Stem ℓ

/-- The `−z` invariant of a placed tile. -/
def Clean (t : TileAt) : Prop := OK (t.2 zm)

def CleanList (ts : List TileAt) : Prop := ∀ t ∈ ts, Clean t

end Drop

end Tile.Construction.Passes.Out.PresenterParentSafe



end

-- source: Tile.Construction.Passes.Tdm.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace StationNamespace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

/-- The original station constructor heads, refined only through the
source TDM state/key field.  Indices, bits, modes and remaining fields
stay symbolic; this is a spelling grammar, not a stock enumeration. -/
def heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kTDM.",
   "c43-r1-north[north17[base,lo[o,o:kTDM.",
   "c43-r1-north[north17[base,ln[e,e:kTDM.",
   "c43-r1-north[north17[base,ln[o,o:kTDM.",
   "c43-r1-north[north17[base,bi[e,e:kTDM.",
   "c43-r1-north[north17[base,bi[o,o:kTDM.",
   "c43-r1-north[north17[base,cp[e,e:kTDM.",
   "c43-r1-north[north17[base,cp[o,o:kTDM.",
   "c43-r1-north[north17[base,branch[e,e:kTDM.",
   "c43-r1-north[north17[base,branch[o,o:kTDM.",
   "c43-r1-north[north17[base,q[e,e:kTDM.",
   "c43-r1-north[north17[base,q[o,o:kTDM.",
   "c43-r1-north[north17[base,d[e,e:kTDM.",
   "c43-r1-north[north17[base,d[o,o:kTDM.",
   "c43-r1-north[north17[base,sa[e,e:kTDM.",
   "c43-r1-north[north17[base,sa[o,o:kTDM.",
   "c43-r1-north[north17[base,store[e,e:kTDM.",
   "c43-r1-north[north17[base,store[o,o:kTDM.",
   "c43-r1-north[north17[base,np[e,e:kTDM.",
   "c43-r1-north[north17[base,np[o,o:kTDM.",
   "c43-r1-north[north17[base,even-jog[e,e:kTDM.",
   "c43-r1-north[north17[base,even-jog[o,o:kTDM.",
   "c43-r1-north[north17[base,even-drop[e,e:kTDM.",
   "c43-r1-north[north17[base,even-drop[o,o:kTDM.",
   "c43-r1-north[north17[base,odd-repair[e,e:kTDM.",
   "c43-r1-north[north17[base,odd-repair[o,o:kTDM.",
   "c43-r1-north[north17[base,return[e,e:kTDM.",
   "c43-r1-north[north17[base,return[o,o:kTDM.",
   "c43-r1-north[north17[bridge,e,e:kTDM.",
   "c43-r1-north[north17[bridge,o,o:kTDM.",
   "c43-r1-guide-in[e,TDM.",
   "c43-r1-guide-in[o,TDM.",
   "c43-r1-edge[guide,e,TDM.",
   "c43-r1-edge[guide,o,TDM.",
   "c43-r1-guide-fork[e,TDM.",
   "c43-r1-guide-fork[o,TDM.",
   "c43-r1-reset-start[e,TDM",
   "c43-r1-reset-start[o,TDM",
   "c43-r1-shear[tdm,"]

/-- The heads by their grammar (`Tile.Construction.Passes.Tdm.StationHeadGrammar.heads`), as
character lists. -/
def headsL : List (List Char) := Tile.Construction.Passes.Tdm.StationHeadGrammar.heads "TDM" "tdm"
    true

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL StemInL)

abbrev Ns (s : String) : Prop := HeadIn heads s

/-- A checked separating literal stem, stable under the original renderer. -/
def Away (l : String) : Prop := ∃ p rest, SepL headsL p ∧ l = p ++ rest

abbrev FaceAway (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ l => Away l)

namespace Z10B

end Z10B

end StationNamespace

namespace NativeReceiver

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

def sourcePass : GLab → Tile.Construction.Passes.Tdn.Core.Pass
  | .rdr j _ _ | .prv j _ _ _ => j

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE)

/-- These are the original scheduled route blocks. The reference stock's
additional one-face LU witness is not a source role. -/
def actualE : List EntR := eT ++ eLo true ++ eLo false ++ eW ++ eH

def RecvMP (l : String) (d : Direction 3) : Prop :=
  Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm l d ∨
      Tile.Construction.Travel.TrvLabelDir.RecvDir l d

open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG Shp)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

end NativeReceiver

namespace SourceRoute

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Passes.Tdn.StructJ (entsN)

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The predecessor in the original checked list, including its original
producer at index zero. It is not an assumed earlier-prefix occupant. -/
def previous (pred : Pt) (xs : List Ent) (i : Nat) : Pt :=
  match i with
  | 0 => pred
  | k+1 => ((xs[k]?).map Ent.c).getD pred

def offset (c : Nat) : Position 3 := pos (32*(c : Int)) 0 0

def renderEntry (f : NativeFrame) (word : WordVersion)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (en : Ent) : StringMove :=
  (Position.translate (offset col.val) (P en.c),
    Tile.Construction.Frames.Frozen.tile f.turn
      (Tile.Construction.Passes.Tdm.StationRef.strTileM jm mu p (word.bits[col.val]'col.isLt) en))

end

end SourceRoute

end Tile.Construction.Passes.Tdm.StationRegistration



end

-- source: Tile.Construction.Passes.Tdm.TdnConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent LL)

noncomputable section

def stationSites (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) : List (Position 3) :=
  (Tile.Construction.Passes.Tdn.StructJ.entsN p (w.bits[c.val]'c.isLt)).map
    (fun en => P (sx (32 * (c.val : Int)) en.c))

def allStationSites (w : WordVersion) (p : Bool) :
    List (Position 3) :=
  (List.finRange w.bits.length).flatMap (stationSites w p)

end

end Tile.Construction.Passes.Tdm.TdnConsistent



end

-- source: Tile.Construction.Passes.Fan.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

end Tile.Construction.Passes.Fan.Links

namespace Tile.Construction.Passes.Fan.Links.HeaderLabel

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open _root_.String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

/-- The two source LO header ports' spellings (51-byte literals). -/
def headerText (q : Bool) : String :=
  if q then "c43-r1-FAN0:north[north17[base,lo[o,o:kFAN0.14,3]]]"
  else "c43-r1-FAN0:north[north17[base,lo[e,e:kFAN0.14,3]]]"

/-- The side-`k` spelling of the LO header port. -/
def sideHeader (side : Fin 4) (q : Bool) : String :=
  "c43-r1-FAN" ++ toString side.val ++ ":north[north17[base,lo[" ++
    (if q then "o,o" else "e,e") ++ ":kFAN" ++ toString side.val ++ ".14,3]]]"

end Tile.Construction.Passes.Fan.Links.HeaderLabel

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

/-- A positioned structural FAN tile. -/
abbrev FMove := PhysicalMove 3 Label

/-- A raw face match: `a` lies on face `e` of `b`, the two facing faces carry one label. -/
def FLink (a b : FMove) : Prop :=
  ∃ e : Direction 3, Position.translate e.step b.1 = a.1 ∧
    ∃ l, b.2 e = some l ∧ a.2 e.opposite = some l

/-- A raw FAN chain starting at `x`. -/
def FCh : FMove → List FMove → Prop
  | _, [] => True
  | x, y :: l => FLink x y ∧ FCh y l

/-- A raw FAN move placed by a native frame, spelled for side `side`. -/
def phiF (side : Fin 4) (f : NativeFrame) (m : FMove) : Move :=
  (f.place m.1, fanTile side m.2)

/-- The reference system of the structural FAN stock. -/
abbrev refS : System 3 Label := Tile.Construction.Passes.Fan.J.refFanS

section Root

variable (root : Root)

/-- The finality flag of FAN column `c`. -/
abbrev fanLast (c : ℕ) : Bool := decide (c + 1 = root.fanWord.bits.length)

/-- The FAN station row: columns `0, …, L-1`. -/
def fanStations : List Move :=
  (List.finRange root.fanWord.bits.length).flatMap fun c => placed (.fanStation root c)

attribute [local irreducible] FCh

/-- The translated segment `j` of a root's reset. -/
def segP (p : Parity) (L j : ℕ) (side : Fin 4) (f : NativeFrame) : List Move :=
  (Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (j = L)) j).map (phiF side f)

/-- The reset's segments `j = m, m-1, …, 1` (`m ≤ L`). -/
def segsP (p : Parity) (L m : ℕ) (side : Fin 4) (f : NativeFrame) : List Move :=
  (List.range m).reverse.flatMap fun i => segP p L (i + 1) side f

/-- **The FAN moves of a live root through the gate of `bay`, in source order.** -/
def fanTrunk (live : root.fanFinalState = .done) (bay : Bay) : List Move :=
  fanStations root ++ placed (.fanReset root live) ++
    (placed (.fanHead root live)).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1) ++
    placed (.fanGate root live bay)

end Root

end Tile.Construction.Passes.Fan.Links



end

-- source: Tile.Construction.Passes.Tdm.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationParents

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

abbrev LL := Tile.Construction.Passes.Lift.Lift1J.LL

abbrev MoveL := Tile.Construction.Passes.Lift.Lift1J.MoveL

abbrev Pass := Tile.Construction.Passes.Tdm.Core.Pass

def tdmBase (j : Pass) (mu p b : Bool) : LL → String
  | .lo _ n => Tile.Construction.Passes.Tdm.North.lo j mu p n
  | .ln e => Tile.Construction.Passes.Tdm.North.localLab j mu p "ln" [toString e.val]
  | .bi => Tile.Construction.Passes.Tdm.North.localLab j mu p "bi" []
  | .cp => Tile.Construction.Passes.Tdm.North.localLab j mu p "cp" []
  | .branch v =>
      Tile.Construction.Passes.Tdm.North.localLab j mu p "branch"
          [Tile.Construction.Passes.Tdm.North.bitName v]
  | .q v => Tile.Construction.Passes.Tdm.North.localLab j mu p "q"
              [Tile.Construction.Passes.Tdm.North.bitName v]
  | .d v => Tile.Construction.Passes.Tdm.North.localLab j mu p "d"
              [Tile.Construction.Passes.Tdm.North.bitName v]
  | .sa v => Tile.Construction.Passes.Tdm.North.sa j mu p v
  | .store e => Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "store"
      [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e]
  | .northPath n =>
      Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "np" [toString n]
  | .evenJog e =>
      Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "even-jog" [toString e.val]
  | .evenDrop e =>
      Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "even-drop" [toString e.val]
  | .oddRepair n =>
      Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "odd-repair" [toString n]
  | .returnPath n =>
      Tile.Construction.Passes.Tdm.North.transitionLab j mu p b "return" [toString n]
  | .bridge k o => Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b k o
  | .guide .entrance =>
      Tile.Construction.Passes.Tdm.Core.modeSpell mu
          (Tile.Construction.Passes.Tdm.Core.guidePortSpell j p .entrance)
  | .guide (.edge k) =>
      Tile.Construction.Passes.Tdm.Core.modeSpell mu
          (Tile.Construction.Passes.Tdm.Core.guidePortSpell j p (.edge k))
  | .guide .fork =>
      Tile.Construction.Passes.Tdm.Core.modeSpell mu
          (Tile.Construction.Passes.Tdm.Core.guidePortSpell j p .fork)
  | .reset => Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j mu p
  | .shear _ _ => ""
  | .missing => ""

def tdmSpell (j : Pass) (mu p b : Bool) : LL → String
  | .shear l k => Tile.Construction.Family.F0Tdm.shearSpelling (tdmSpell j mu p b l) k
  | .missing => "<missing-crossing>"
  | l => tdmBase j mu p b l

def nativePatchN (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    PhysicalTile 3 LL :=
  let y := Tile.Construction.Passes.Tdm.North.sourceStoreY b
  let x0 := Tile.Construction.Passes.Tdm.North.storeX p
  let x1 : Int := if p then 5 else 3
  if q = pos x0 (y-1) 2 then Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp
                              (some (.bridge 0 false))
  else if q = pos x0 y 2 then Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym
                                  (some (.bridge 0 true))
  else if q = pos x1 y 3 then Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym
                                  (some (.bridge 1 false))
  else if q = pos x1 (y-1) 3 then Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp
                                      (some (.bridge 1 true))
  else t

def asTdnCrossing : Tile.Construction.Passes.Tdm.StationShear.Crossing →
    Tile.Construction.Passes.Tdn.Station.Crossing
  | .north => .north
  | .returning => .returning

def ordered (j : Pass) (mu p b : Bool) :
    List Tile.Construction.Passes.Tdm.North.Move :=
  (Tile.Construction.Passes.Tdm.North.nativeStation j mu p b).flatMap fun m =>
    let moved := Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mu p b m
    if m.1 = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
      Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge j mu p b ++ [moved]
    else if m.1 = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
      Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge j mu p b ++ [moved]
    else [moved]

def guide (j : Pass) (mu p : Bool) : List Tile.Construction.Passes.Tdm.North.Move :=
  (List.finRange 63).map fun i =>
    (Tile.Construction.Passes.Tdm.North.point
        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i),
     GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel (j,mu,p))
       (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i))

def referenceSpell (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdn.StructJ.GLab → String
  | .rdr _ _ l => tdmSpell j mu p b l
  | .prv _ _ _ l => tdmSpell j mu p b l

end Tile.Construction.Passes.Tdm.StationParents



end

-- source: Tile.Construction.Passes.Delay.Generation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Out.OutgoingSource

/-- The last generation of a DELAY stage on word `w`. -/
def lastGeneration (w : List Bool) : ℕ := Tile.Construction.Passes.Delay.Transducer.phasePass
    (w.length - 1)

/-- The premise of `stage_stop`: a true head and at least two bits. -/
def Stoppable (w : List Bool) : Prop := w.head? = some true ∧ 2 ≤ w.length

/-- **The DELAY bound on one run context.** -/
def DelayBounded (ctx : RunContext) : Prop :=
  ∀ run : DelayRun, ctx.kind = .delay run → Stoppable run.original.bits →
    run.generation ≤ lastGeneration run.original.bits

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Passes.Delay.ContinuationSeams
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ContinuationSeams

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece RunContext NativeFrame)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

open Tile.Construction.Passes.Fup.Links (Seam)

noncomputable section

def finalHeadIndex : Fin (headPoints (-1) 0).length :=
  ⟨50, by rw [Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega⟩

def emittedHeadLast (run : DelayRun) : Move :=
  (run.frame.place (pos (-1) 18 0),
    Tile.Construction.Passes.Out.OutgoingSource.delayTile run.frame.turn
      (headTile run.mode run.parity run.key
        (nextLaunch run.mode run.parity run.key) (-1) 0 finalHeadIndex))

end

end Tile.Construction.Passes.Delay.ContinuationSeams



end

-- source: Tile.Construction.Passes.Out.OutgoingParity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParity

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Delay.Control (Parity uniformLaunch)

/-- `true` iff `m` is odd. -/
def oddB (m : ℕ) : Bool := m % 2 == 1

/-- The parity parameter of a run.  For DELAY it is the retained entry
parity; the generation parity `DelayRun.parity` is derived from it. -/
def runBit : RunKind → Bool
  | .out _ odd => odd
  | .lift1 p => p.toBool
  | .copy p _ _ => p.toBool
  | .travel p _ => p.toBool
  | .delay run => run.entryParity.toBool
  | .tdm _ _ p => p
  | .tdn _ p => p

/-- The handoff arms of the outgoing source. -/
inductive Arm where
  | bterm | lift1 | copy0 | copy1 | travel | delayGen | delayExit | tdm | tdn
  deriving DecidableEq, Repr

/-- Whether an arm flips the parity parameter. -/
def Arm.flip : Arm → Bool
  | .delayGen | .delayExit => false
  | _ => true

/-- The number of flipping arms. -/
def flips (arms : List Arm) : ℕ := (arms.map fun a => if a.flip then 1 else 0).sum

/-- Every source edge is a context-preserving local step or a literal handoff. -/
theorem sourceGraph_local_or_handoff {b c : Occurrence} (g : SourceGraph b c) :
    b.source.context = c.source.context ∨
      b.source.handoff b.frame = some (.outgoing c.source.context c.frame) := by
  cases g with
  | serial source _ _ _ => exact Or.inl (by rw [source])
  | pending _ _ refine _ =>
      left
      unfold PendingRefinement at refine
      split at refine
      next w d p _ _ w' d' p' _ _ hb hc =>
        obtain ⟨hw, hd, hp, -⟩ := refine
        rw [hb, hc]; subst hw; subst hd; subst hp; rfl
      next => exact refine.elim
  | join join _ _ _ _ => exact Or.inl join.context_eq
  | handoff target _ _ _ => exact Or.inr target

/-- The TDN key ending chain `k`'s last TRAVEL stage. -/
def tdnKey : ℕ → Tile.Construction.Travel.TrvKey.Key
  | 0 => .tdn0
  | 1 => .tdn1
  | _ => .tdn3

/-- The TDN pass offset of chain `k`. -/
def tdnOffset : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | _ => 9

/-- A DELAY stage of `g` generations: `g` generation handoffs, then the exit. -/
def delayArms (g : ℕ) : List Arm := List.replicate g .delayGen ++ [.delayExit]

/-- A TRAVEL stage with counter `v`: `v + 1` route handoffs. -/
def travelArms (v : ℕ) : List Arm := List.replicate (v + 1) .travel

/-- OUT/BTERM to the first TRAVEL station. -/
def liftArms : List Arm := [.bterm, .lift1, .copy0, .copy1]

/-- TDN passes from offset `off` to pass 11: `11 − off` route handoffs. -/
def tdnArms (off : ℕ) : List Arm := List.replicate (11 - off) .tdn

/-- **The handoff arms of chain `k`** from the OUT root to `tdnRoute _ 11 _`,
for counters `V` and DELAY generation counts `g₁ g₂ g₃`
(`docs/r5-transport-proof.md` §2.1 table; `Tile.Construction.Model.Scale.counters`, `turnAt`). -/
def schedule (g₁ g₂ g₃ : ℕ) : ℕ → List ℕ → List Arm
  | 0, [a, b] => liftArms ++ travelArms a ++ travelArms b ++ tdnArms (tdnOffset 0)
  | 1, [a, b, c] => liftArms ++ travelArms a ++ delayArms g₁ ++ travelArms b ++ travelArms c ++
      tdnArms (tdnOffset 1)
  | 3, [a, b, c, d, e] => liftArms ++ travelArms a ++ delayArms g₁ ++ travelArms b ++
      List.replicate 3 .tdm ++ delayArms g₂ ++ travelArms c ++ delayArms g₃ ++
      travelArms d ++ travelArms e ++ tdnArms (tdnOffset 3)
  | _, _ => []

end Tile.Construction.Passes.Out.OutgoingParity



end

-- source: Tile.Construction.Passes.Delay.NewRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.NewRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

abbrev Dep (run : DelayRun) := ∃ ph bit first final, run.key = .deposit ph bit first final

abbrev origin (run : DelayRun) := columnOrigin run.word.bits.length (run.word.bits.length-1)

abbrev pointPos (a : Params) (i : Fin (newPoints a).length) :=
  Tile.Construction.Passes.Delay.StageGeometry.pointPosition
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i)

abbrev priorPos (a : Params) (i : Fin (newPoints a).length) :=
  Tile.Construction.Passes.Delay.StageGeometry.pointPosition
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior (newPoints a)
        Tile.Construction.Passes.Delay.DepositRepairGeometry.producer i)

theorem source_length (run : DelayRun) (dep : Dep run) (j : Fin 4) :
    ((SourcePiece.delayNew run dep).moves j).length = (newPoints
        (depositParams run dep)).length := by
  simp only [SourcePiece.moves,List.length_map,List.length_finRange]

def sourceIndex (run : DelayRun) (dep : Dep run) (r : Occurrence)
    (source : r.source = .delayNew run dep) : Fin (newPoints (depositParams run dep)).length :=
  ⟨r.index.val, by
    have length:=congrArg (fun P : SourcePiece => (P.moves r.frame.turn).length) source
    rw [source_length] at length
    exact lt_of_lt_of_eq r.index.isLt length⟩

end

end Tile.Construction.Passes.Delay.NewRegistration



end

-- source: Tile.Construction.Passes.Delay.GenerationAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GenerationAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

/-- The generation-exit pieces of one DELAY run. -/
def GenExit (R : DelayRun) (s : SourcePiece) : Prop :=
  (∃ (phase : Nat) (key : R.key = .idle phase), s = .delayIdle R phase key) ∨
  (∃ (dep : ∃ phase bit first final, R.key = .deposit phase bit first final)
    (cont : Tile.Construction.Passes.Delay.West.continuing R.key = true), s = .delayTail R dep cont)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Delay.GenerationAncestry



end

-- source: Tile.Construction.Passes.Fan.OutgoingExitCapCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutgoingExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Fan.OutgoingExitCapCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutgoingCoordinates

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

end Tile.Construction.Passes.Fan.OutgoingCoordinates

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutgoingExitCapGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

/-- The finality flag of column `c` of a word of length `L`. -/
abbrev lastColumn (L c : Nat) : Bool := decide (c + 1 = L)

end Tile.Construction.Passes.Fan.OutgoingExitCapGeometry

set_option autoImplicit false



end

-- source: Tile.Construction.Passes.Tdn.IncomingExitCap
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdn.RouteWriters

namespace Tile.Construction.Passes.Tdn.IncomingExitCap

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The finality flag of column `j` of a word of length `L`. -/
abbrev lastColumn (L j : Nat) : Bool := decide (j + 1 = L)

end Tile.Construction.Passes.Tdn.IncomingExitCap



end

-- source: Tile.Construction.Passes.Out.OutgoingPassWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The source is not an OUT station (the only pending-refinement and FAN-launch target). -/
def NotOutStation (piece : SourcePiece) : Prop :=
  match piece with
  | .outStation .. => False
  | _ => True

end Tile.Construction.Passes.Out.OutgoingPassWriters



end

-- source: Tile.Construction.Passes.Tdn.RouteRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp ym)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Tdm.RouteRegistration (previous)

abbrev actualE := Tile.Construction.Passes.Tdm.RouteRegistration.actualE

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

def view {L : Type} (M : PhysicalTile 3 LR → PhysicalTile 3 L)
    (m : PhysicalMove 3 LR) : PhysicalMove 3 L := (m.1,M m.2)

/-- The original next station's source LU is independent of the read bit,
while the source occurrence still retains that actual bit in its word. -/
abbrev stationLU (j : Pass) (p : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Passes.Tdm.North.tile2 Tile.Checker.TreeStock.zm
      (Tile.Construction.Passes.Tdn.Core.lo j p 3)
    Tile.Checker.TreeStock.xp (Tile.Construction.Passes.Tdn.Station.localLab j p "ln" [toString 0])

attribute [local irreducible] SourcePiece.moves

end Tile.Construction.Passes.Tdn.RouteRegistration

namespace Tile.Construction.Passes.Tdn.RouteRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.History

open Tile.Construction.Passes.Tdn.Core (Pass)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdn.RouteRegistration



end


