-- Prove2me | Definitions.hex_f5.hex_dd.Def_Tile_Construction_Prefix_StockProbeLabels_grp
-- name    : Tile_Construction_Prefix_StockProbeLabels_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:59:03.384815+00:00
-- url     : https://prove2.me/theorems/f5dd369a-8ddc-4d6e-b035-47ea6a96f05c
-- title:
--   Prefix.StockProbeLabels and 29 more modules
-- statement:
--   Definition layer of 30 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Prefix.SourceStateClass`, `Tile.Construction.Prefix.Encoding`, `Tile.Construction.Prefix.ReaderRetFrame`, `Tile.Construction.Prefix.ReaderBackwriteProducer`, `Tile.Construction.Prefix.EvenLabelData`, `Tile.Construction.Prefix.ReaderChainJoin`, `Tile.Construction.Prefix.ReturnInternal`, `Tile.Construction.Prefix.StationRouteReceivers`, `Tile.Construction.Prefix.ReaderRoute`, `Tile.Construction.Prefix.OddContinuation`, `Tile.Construction.Prefix.ReturnLoReceiver`, `Tile.Construction.Prefix.StringLo3`, `Tile.Construction.Prefix.StockLabels`, `Tile.Construction.Prefix.ReturnRoute`, `Tile.Construction.Prefix.EvenCodebookPremises`, `Tile.Construction.Prefix.ReaderSchedule`, `Tile.Construction.Prefix.ProbeTailSpellReflectNorth`, `Tile.Construction.Prefix.StationSupport`, `Tile.Construction.Prefix.EvenReaderGeometry`, `Tile.Construction.Prefix.ProbeTailRoutePt`, `Tile.Construction.Prefix.ResetSegments`, `Tile.Construction.Prefix.ForkKeySeparation`, `Tile.Construction.Prefix.PolylineAdjacency`, `Tile.Construction.Prefix.ProbeTailWorkingResetGeometry`, `Tile.Construction.Prefix.DoubleRoute`, `Tile.Construction.Prefix.ChainRegistration`, `Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections`, `Tile.Construction.Prefix.EvenStoreStart`, `Tile.Construction.Prefix.ReturnReceiver`, `Tile.Construction.Prefix.StockProbeLabels`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/SourceStateClass.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Encoding.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderRetFrame.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderBackwriteProducer.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenLabelData.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderChainJoin.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReturnInternal.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationRouteReceivers.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderRoute.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/OddContinuation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReturnLoReceiver.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StringLo3.lean and 18 more modules

import Definitions.hex_6e.hex_33.Def_Tile_Construction_Prefix_PathGeometry
import Definitions.hex_6f.hex_fb.Def_Tile_Construction_Prefix_StockProbe
import Definitions.hex_df.hex_b7.Def_Tile_Construction_Family_ApexSeamF0GuideFree_grp
import Definitions.hex_9d.hex_05.Def_Tile_Construction_Prefix_EvenLabelDataPart0_part2
import Definitions.hex_4a.hex_68.Def_Tile_Construction_Prefix_EvenLabelDataPart2_part2
import Definitions.hex_e8.hex_40.Def_Tile_Construction_Prefix_EvenLabelDataPart1_part2
import Definitions.hex_62.hex_39.Def_Tile_Construction_Prefix_EvenLabelDataPart3
import Definitions.hex_80.hex_c8.Def_Tile_Construction_Prefix_EvenLabelDataPart2
import Definitions.hex_a4.hex_cd.Def_Tile_Construction_Prefix_EvenLabelDataPart0
import Definitions.hex_59.hex_6c.Def_Tile_Construction_Prefix_EvenLabelDataPart1
import Definitions.hex_e2.hex_58.Def_Tile_Construction_Prefix_EvenLabelDataPart3_part2
import Definitions.hex_26.hex_e3.Def_Tile_Construction_Probe_Word
import Definitions.hex_4b.hex_ad.Def_Tile_Construction_Passes_Out_CarriedWord
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.SplitIfs

-- source: Tile.Construction.Prefix.SourceStateClass
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.Transition

def writtenFrom (options : List Word) (pfx : Word) (b : Bool)
    (output : Word → Word) : Bool :=
  match (options.filter fun w => pfx ++ [b] <+: w).head? with
  | none => b
  | some w => (output w).getD pfx.length b

/-- Source output can be computed without evaluating the dependent prefix
membership used to construct the successor control state. -/
def sourceWritten : State → Bool → Bool
  | .head, b | .bad, b | .done, b => b
  | .d0 p, b | .d1 p, b => writtenFrom directionOptions p.1 b id
  | .mark p, b => writtenFrom separatorOptions p.1 b (fun _ => separatorWord false)
  | .a _ saved p, b => writtenFrom bitOptions p.1 b (fun _ => bitWord saved)
  | .b i p, b => writtenFrom (counterOptions i) p.1 b
      (fun w => if isBit w then w else separatorWord false)
  | .body p, b => writtenFrom bodyOptions p.1 b bodyOutput
  | .probe p, b => writtenFrom bitOrZeroSeparatorOptions p.1 b id
  | .ending p, b => writtenFrom [endWord] p.1 b id

end Tile.Construction.Prefix.StationTemplateAgreement



end

-- source: Tile.Construction.Prefix.Encoding
section

set_option autoImplicit false

namespace Tile.Construction.Prefix

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Q6serGen

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

def q6RestoreCounter
    (c : List (Bool × Bool)) : List (Bool × Bool) :=
  c.map fun x => (x.1, x.1)

def q6RestoreCB
    (cb : List (List (Bool × Bool))) : List (List (Bool × Bool)) :=
  cb.map q6RestoreCounter

def counterFields (ss : Option Nat) :
    Nat → List (List (Bool × Bool)) →
      List (Bool × List (Bool × Bool))
  | _, [] => []
  | i, c :: cs =>
      (decide (ss = some i), c) :: counterFields ss (i + 1) cs

def bodySyms (c : Content) (mk : Marks) : List Sym :=
  Sym.B (decide (mk.bstar = some 0))
      (decide (mk.bdag = some 0)) ::
    recsFrom c mk 1 c.n

end Tile.Construction.Prefix



end

-- source: Tile.Construction.Prefix.ReaderRetFrame
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderRetFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderTriggerWord

/-- The Q6SER row's last-station frame, fixed by the chain's first move. -/
def qFrame (C : ℕ) : Position 3 := pos (32 * ((C : ℤ) + 1)) 0 0

/-- The RET reader base supplied by the chain's first probe-station origin. -/
def retBase (C M : ℕ) : Position 3 := pos (32 * ((C : ℤ) - M)) 17 (-14)

end Tile.Construction.Prefix.ReaderRetFrame



end

-- source: Tile.Construction.Prefix.ReaderBackwriteProducer
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderBackwriteProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (qrun)

section Hits

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end Hits

/-- The BACKWRITE cell `(-96, 20, -15)` of the Q6SER trigger station. -/
def backwriteCell : Position 3 := pos (-96) 20 (-15)

end Tile.Construction.Prefix.ReaderBackwriteProducer



end

-- source: Tile.Construction.Prefix.EvenLabelData
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenLabelData

open Tile.Checker Tile.Checker.IndexTree Tile.Checker.Q6LabelDescriptor

noncomputable def labelsDescTree : LocatedTree Descriptor 0 102405 :=
  (LocatedTree.node (lo := nat_lit 0) (nl := nat_lit 51202) (nr := nat_lit 51202) (LocatedTree.node (lo := nat_lit 0) (nl := nat_lit 25601) (nr := nat_lit 25600) (LocatedTree.node (lo := nat_lit 0) (nl := nat_lit 12800) (nr := nat_lit 12800) (LocatedTree.node (lo := nat_lit 0) (nl := nat_lit 6400) (nr := nat_lit 6399) (LocatedTree.node (lo := nat_lit 0) (nl := nat_lit 3200) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 0) (nl := nat_lit 1600) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 0)
    (nl := nat_lit 800) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 0) (nl := nat_lit 400) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 0) (nl := nat_lit 200) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 0) (nl := nat_lit 100) (nr := nat_lit 99) labelsDescBlock0 (.ordinary (.before ⟨nat_lit 100, Nat.le_of_ble_eq_true rfl⟩) .retEven "c43-r1-Q6SER-periodic-return[terminal,4]") labelsDescBlock1) (.ordinary (.before ⟨nat_lit 200, Nat.le_of_ble_eq_true rfl⟩) .sealEven
    "c43-r1-edge[Q6SEAL,west,27]") (LocatedTree.node (lo := nat_lit 201) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock2 (.ordinary (.before ⟨nat_lit 300, Nat.le_of_ble_eq_true rfl⟩) .double "out[e,Q6SER.P.15.0.p,0") labelsDescBlock3)) (.ordinary (.before ⟨nat_lit 400, Nat.le_of_ble_eq_true rfl⟩) .workingReset "c43-r1-edge[lower,e,first,3]") (LocatedTree.node (lo := nat_lit 401) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 401) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock4 (.ordinary (.before ⟨nat_lit 500, Nat.le_of_ble_eq_true rfl⟩) .workingReset "c43-r1-reset-arrive[e]") labelsDescBlock5) (.ordinary (.before ⟨nat_lit 600, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.BODY.15.0.p00010],12") (LocatedTree.node (lo := nat_lit 601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock6 (.ordinary (.before ⟨nat_lit 700, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.BODY.15.0.p0001],22")
    labelsDescBlock7))) (.ordinary (.before ⟨nat_lit 800, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.DONE.15.0.p],32") (LocatedTree.node (lo := nat_lit 801) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 801) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock8 (.ordinary (.before ⟨nat_lit 900, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6
    "AL,mark,c43-r1-guide-in[e,Q6SER.E.15.0.p00100],42") labelsDescBlock9) (.ordinary (.before ⟨nat_lit 1000, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.E.15.0.p0010],52") (LocatedTree.node (lo := nat_lit 1001) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock10 (.ordinary (.before ⟨nat_lit 1100, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.E.15.0.p001],62") labelsDescBlock11)) (.ordinary (.before ⟨nat_lit 1200, Nat.le_of_ble_eq_true rfl⟩)
    .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.E.15.0.p00],72") (LocatedTree.node (lo := nat_lit 1201) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 1201) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock12 (.ordinary (.before ⟨nat_lit 1300, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.E.15.0.p0],82") labelsDescBlock13) (.ordinary (.before ⟨nat_lit 1400, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.P.15.0.p00000],11")
    (LocatedTree.node (lo := nat_lit 1401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock14 (.ordinary (.before ⟨nat_lit 1500, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.P.15.0.p00001],21") labelsDescBlock15)))) (.ordinary (.before ⟨nat_lit 1600, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.P.15.0.p0000],31") (LocatedTree.node (lo := nat_lit 1601) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 1601) (nl := nat_lit
    399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 1601) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 1601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock16 (.ordinary (.before ⟨nat_lit 1700, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.P.15.0.p00010],41") labelsDescBlock17) (.ordinary (.before ⟨nat_lit 1800, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.P.15.0.p0001],51") (LocatedTree.node (lo := nat_lit
    1801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock18 (.ordinary (.before ⟨nat_lit 1900, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.P.15.0.p000],61") labelsDescBlock19)) (.ordinary (.before ⟨nat_lit 2000, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.P.15.0.p00],71") (LocatedTree.node (lo := nat_lit 2001) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 2001) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock20
    (.ordinary (.before ⟨nat_lit 2100, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "AL,mark,c43-r1-guide-in[e,Q6SER.P.15.0.p0],81") labelsDescBlock21) (.ordinary (.before ⟨nat_lit 2200, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,backwrite,e,100") (LocatedTree.node (lo := nat_lit 2201) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock22 (.ordinary (.before ⟨nat_lit 2300, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,backwrite,e,191") labelsDescBlock23))) (.ordinary (.before ⟨nat_lit 2400,
    Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,backwrite,e,281") (LocatedTree.node (lo := nat_lit 2401) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 2401) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 2401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock24 (.ordinary (.before ⟨nat_lit 2500, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,backwrite,e,371") labelsDescBlock25) (.ordinary (.before ⟨nat_lit 2600, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6
    "R,backwrite,e,461") (LocatedTree.node (lo := nat_lit 2601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock26 (.ordinary (.before ⟨nat_lit 2700, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,backwrite,e,551") labelsDescBlock27)) (.ordinary (.before ⟨nat_lit 2800, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,backwrite,e,641") (LocatedTree.node (lo := nat_lit 2801) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 2801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock28
    (.ordinary (.before ⟨nat_lit 2900, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,double-store,e,Q6SER.BODY.15.0.p0001,0,13") labelsDescBlock29) (.ordinary (.before ⟨nat_lit 3000, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,double-store,e,Q6SER.BODY.15.0.p00010,1,6") (LocatedTree.node (lo := nat_lit 3001) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock30 (.ordinary (.before ⟨nat_lit 3100, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,double-store,e,Q6SER.E.15.0.p,1,23") labelsDescBlock31))))) (.ordinary
    (.before ⟨nat_lit 3200, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,double-store,e,Q6SER.E.15.0.p00,1,16") (LocatedTree.node (lo := nat_lit 3201) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 3201) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 3201) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 3201) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 3201) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock32 (.ordinary (.before ⟨nat_lit 3300, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,double-store,e,Q6SER.E.15.0.p0010,0,9") labelsDescBlock33) (.ordinary (.before ⟨nat_lit 3400, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,double-store,e,Q6SER.P.15.0.p,0,26") (LocatedTree.node (lo := nat_lit 3401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock34 (.ordinary (.before ⟨nat_lit 3500, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,double-store,e,Q6SER.P.15.0.p00,0,19") labelsDescBlock35))
    (.ordinary (.before ⟨nat_lit 3600, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,double-store,e,Q6SER.P.15.0.p0000,0,11") (LocatedTree.node (lo := nat_lit 3601) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 3601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock36 (.ordinary (.before ⟨nat_lit 3700, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6 "R,double-store,e,Q6SER.P.15.0.p00000,1,4") labelsDescBlock37) (.ordinary (.before ⟨nat_lit 3800, Nat.le_of_ble_eq_true rfl⟩) .edgeQ6
    "R,double-store,e,Q6SER.P.15.0.p0001,1,21") (LocatedTree.node (lo := nat_lit 3801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock38 (.ordinary (.before ⟨nat_lit 3900, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.BAD,35") labelsDescBlock39))) (.ordinary (.before ⟨nat_lit 4000, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.DONE.b1.seen1.p,13") (LocatedTree.node (lo := nat_lit 4001) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 4001) (nl := nat_lit 199) (nr
    := nat_lit 199) (LocatedTree.node (lo := nat_lit 4001) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock40 (.ordinary (.before ⟨nat_lit 4100, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.E.b0.seen1.p,48") labelsDescBlock41) (.ordinary (.before ⟨nat_lit 4200, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.E.b0.seen1.p00,26") (LocatedTree.node (lo := nat_lit 4201) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock42 (.ordinary (.before ⟨nat_lit 4300, Nat.le_of_ble_eq_true rfl⟩)
    .edgeGuide "e,PROBE6.E.b0.seen1.p001,60") labelsDescBlock43)) (.ordinary (.before ⟨nat_lit 4400, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.E.b0.seen1.p00100,39") (LocatedTree.node (lo := nat_lit 4401) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 4401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock44 (.ordinary (.before ⟨nat_lit 4500, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.E.b1.seen1.p0,17") labelsDescBlock45) (.ordinary (.before ⟨nat_lit
    4600, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.E.b1.seen1.p00,51") (LocatedTree.node (lo := nat_lit 4601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock46 (.ordinary (.before ⟨nat_lit 4700, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.E.b1.seen1.p0010,2") labelsDescBlock47)))) (.ordinary (.before ⟨nat_lit 4800, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.E.b1.seen1.p00100,8") (LocatedTree.node (lo := nat_lit 4801) (nl := nat_lit 799) (nr := nat_lit 799)
    (LocatedTree.node (lo := nat_lit 4801) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 4801) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 4801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock48 (.ordinary (.before ⟨nat_lit 4900, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b0.seen1.p0,42") labelsDescBlock49) (.ordinary (.before ⟨nat_lit 5000, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b0.seen1.p000,20") (LocatedTree.node
    (lo := nat_lit 5001) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock50 (.ordinary (.before ⟨nat_lit 5100, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b0.seen1.p0000,55") labelsDescBlock51)) (.ordinary (.before ⟨nat_lit 5200, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b0.seen1.p00001,33") (LocatedTree.node (lo := nat_lit 5201) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 5201) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock52 (.ordinary
    (.before ⟨nat_lit 5300, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b0.seen1.p00010,11") labelsDescBlock53) (.ordinary (.before ⟨nat_lit 5400, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b1.seen0.p,46") (LocatedTree.node (lo := nat_lit 5401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock54 (.ordinary (.before ⟨nat_lit 5500, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b1.seen0.p00,24") labelsDescBlock55))) (.ordinary (.before ⟨nat_lit 5600, Nat.le_of_ble_eq_true
    rfl⟩) .edgeGuide "e,PROBE6.P.b1.seen0.p000,59") (LocatedTree.node (lo := nat_lit 5601) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 5601) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 5601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock56 (.ordinary (.before ⟨nat_lit 5700, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b1.seen0.p00000,37") labelsDescBlock57) (.ordinary (.before ⟨nat_lit 5800, Nat.le_of_ble_eq_true rfl⟩)
    .edgeGuide "e,PROBE6.P.b1.seen1.p,15") (LocatedTree.node (lo := nat_lit 5801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock58 (.ordinary (.before ⟨nat_lit 5900, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b1.seen1.p0,4") labelsDescBlock59)) (.ordinary (.before ⟨nat_lit 6000, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b1.seen1.p000,28") (LocatedTree.node (lo := nat_lit 6001) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 6001) (nl := nat_lit 99)
    (nr := nat_lit 99) labelsDescBlock60 (.ordinary (.before ⟨nat_lit 6100, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b1.seen1.p0000,6") labelsDescBlock61) (.ordinary (.before ⟨nat_lit 6200, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b1.seen1.p00001,40") (LocatedTree.node (lo := nat_lit 6201) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock62 (.ordinary (.before ⟨nat_lit 6300, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.P.b1.seen1.p00010,19") labelsDescBlock63))))))
    (.ordinary (.before ⟨nat_lit 6400, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.S.b1.seen0.p,53") (LocatedTree.node (lo := nat_lit 6401) (nl := nat_lit 3199) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 6401) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 6401) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 6401) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 6401) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 6401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock64 (.ordinary (.before ⟨nat_lit 6500, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.S.b1.seen0.p00,31") labelsDescBlock65) (.ordinary (.before ⟨nat_lit 6600, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,PROBE6.S.b1.seen0.p0001,0") (LocatedTree.node (lo := nat_lit 6601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock66 (.ordinary (.before ⟨nat_lit 6700, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,PROBE6.S.b1.seen0.p00010,44") labelsDescBlock67)) (.ordinary (.before ⟨nat_lit 6800, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.1.0.p0,22") (LocatedTree.node (lo := nat_lit 6801) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 6801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock68 (.ordinary (.before ⟨nat_lit 6900, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.1.0.p00,57") labelsDescBlock69) (.ordinary (.before ⟨nat_lit 7000, Nat.le_of_ble_eq_true
    rfl⟩) .edgeGuide "e,Q6SER.A.1.0.p0000,35") (LocatedTree.node (lo := nat_lit 7001) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock70 (.ordinary (.before ⟨nat_lit 7100, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.1.0.p00001,13") labelsDescBlock71))) (.ordinary (.before ⟨nat_lit 7200, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.1.1.p,48") (LocatedTree.node (lo := nat_lit 7201) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 7201) (nl := nat_lit 199) (nr
    := nat_lit 199) (LocatedTree.node (lo := nat_lit 7201) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock72 (.ordinary (.before ⟨nat_lit 7300, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.1.1.p00,26") labelsDescBlock73) (.ordinary (.before ⟨nat_lit 7400, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.1.1.p000,60") (LocatedTree.node (lo := nat_lit 7401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock74 (.ordinary (.before ⟨nat_lit 7500, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.A.1.1.p00000,39") labelsDescBlock75)) (.ordinary (.before ⟨nat_lit 7600, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.10.0.p,17") (LocatedTree.node (lo := nat_lit 7601) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 7601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock76 (.ordinary (.before ⟨nat_lit 7700, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.10.0.p0,51") labelsDescBlock77) (.ordinary (.before ⟨nat_lit 7800, Nat.le_of_ble_eq_true
    rfl⟩) .edgeGuide "e,Q6SER.A.10.0.p000,2") (LocatedTree.node (lo := nat_lit 7801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock78 (.ordinary (.before ⟨nat_lit 7900, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.10.0.p0000,8") labelsDescBlock79)))) (.ordinary (.before ⟨nat_lit 8000, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.10.0.p00001,42") (LocatedTree.node (lo := nat_lit 8001) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 8001) (nl := nat_lit 399)
    (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 8001) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 8001) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock80 (.ordinary (.before ⟨nat_lit 8100, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.10.1.p0,20") labelsDescBlock81) (.ordinary (.before ⟨nat_lit 8200, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.10.1.p00,55") (LocatedTree.node (lo := nat_lit 8201) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock82 (.ordinary (.before ⟨nat_lit 8300, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.10.1.p0000,33") labelsDescBlock83)) (.ordinary (.before ⟨nat_lit 8400, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.10.1.p00001,11") (LocatedTree.node (lo := nat_lit 8401) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 8401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock84 (.ordinary (.before ⟨nat_lit 8500, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.A.11.0.p,46") labelsDescBlock85) (.ordinary (.before ⟨nat_lit 8600, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.11.0.p00,24") (LocatedTree.node (lo := nat_lit 8601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock86 (.ordinary (.before ⟨nat_lit 8700, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.11.0.p000,59") labelsDescBlock87))) (.ordinary (.before ⟨nat_lit 8800, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.11.0.p00000,37") (LocatedTree.node (lo := nat_lit
    8801) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 8801) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 8801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock88 (.ordinary (.before ⟨nat_lit 8900, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.11.1.p,15") labelsDescBlock89) (.ordinary (.before ⟨nat_lit 9000, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.11.1.p0,4") (LocatedTree.node (lo := nat_lit 9001) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock90 (.ordinary (.before ⟨nat_lit 9100, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.11.1.p000,28") labelsDescBlock91)) (.ordinary (.before ⟨nat_lit 9200, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.11.1.p0000,6") (LocatedTree.node (lo := nat_lit 9201) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 9201) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock92 (.ordinary (.before ⟨nat_lit 9300, Nat.le_of_ble_eq_true rfl⟩)
    .edgeGuide "e,Q6SER.A.11.1.p00001,40") labelsDescBlock93) (.ordinary (.before ⟨nat_lit 9400, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.12.0.p0,19") (LocatedTree.node (lo := nat_lit 9401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock94 (.ordinary (.before ⟨nat_lit 9500, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.12.0.p00,53") labelsDescBlock95))))) (.ordinary (.before ⟨nat_lit 9600, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.12.0.p0000,31") (LocatedTree.node (lo
    := nat_lit 9601) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 9601) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 9601) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 9601) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 9601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock96 (.ordinary (.before ⟨nat_lit 9700, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.12.0.p00001,0")
    labelsDescBlock97) (.ordinary (.before ⟨nat_lit 9800, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.12.1.p,44") (LocatedTree.node (lo := nat_lit 9801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock98 (.ordinary (.before ⟨nat_lit 9900, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.12.1.p00,22") labelsDescBlock99)) (.ordinary (.before ⟨nat_lit 10000, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.12.1.p000,57") (LocatedTree.node (lo := nat_lit 10001) (nl := nat_lit 199) (nr
    := nat_lit 199) (LocatedTree.node (lo := nat_lit 10001) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock100 (.ordinary (.before ⟨nat_lit 10100, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.12.1.p00000,35") labelsDescBlock101) (.ordinary (.before ⟨nat_lit 10200, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.13.0.p,13") (LocatedTree.node (lo := nat_lit 10201) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock102 (.ordinary (.before ⟨nat_lit 10300, Nat.le_of_ble_eq_true rfl⟩)
    .edgeGuide "e,Q6SER.A.13.0.p0,48") labelsDescBlock103))) (.ordinary (.before ⟨nat_lit 10400, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.13.0.p000,26") (LocatedTree.node (lo := nat_lit 10401) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 10401) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 10401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock104 (.ordinary (.before ⟨nat_lit 10500, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.A.13.0.p0000,60") labelsDescBlock105) (.ordinary (.before ⟨nat_lit 10600, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.13.0.p00001,39") (LocatedTree.node (lo := nat_lit 10601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock106 (.ordinary (.before ⟨nat_lit 10700, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.13.1.p0,17") labelsDescBlock107)) (.ordinary (.before ⟨nat_lit 10800, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.13.1.p00,51") (LocatedTree.node (lo :=
    nat_lit 10801) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 10801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock108 (.ordinary (.before ⟨nat_lit 10900, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.13.1.p0000,2") labelsDescBlock109) (.ordinary (.before ⟨nat_lit 11000, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.13.1.p00000,8") (LocatedTree.node (lo := nat_lit 11001) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock110 (.ordinary (.before
    ⟨nat_lit 11100, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.14.0.p,42") labelsDescBlock111)))) (.ordinary (.before ⟨nat_lit 11200, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.14.0.p00,20") (LocatedTree.node (lo := nat_lit 11201) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 11201) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 11201) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 11201) (nl := nat_lit 99)
    (nr := nat_lit 99) labelsDescBlock112 (.ordinary (.before ⟨nat_lit 11300, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.14.0.p000,55") labelsDescBlock113) (.ordinary (.before ⟨nat_lit 11400, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.14.0.p00000,33") (LocatedTree.node (lo := nat_lit 11401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock114 (.ordinary (.before ⟨nat_lit 11500, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.14.1.p,11") labelsDescBlock115)) (.ordinary
    (.before ⟨nat_lit 11600, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.14.1.p0,46") (LocatedTree.node (lo := nat_lit 11601) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 11601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock116 (.ordinary (.before ⟨nat_lit 11700, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.14.1.p000,24") labelsDescBlock117) (.ordinary (.before ⟨nat_lit 11800, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.14.1.p0000,59")
    (LocatedTree.node (lo := nat_lit 11801) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock118 (.ordinary (.before ⟨nat_lit 11900, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.14.1.p00001,37") labelsDescBlock119))) (.ordinary (.before ⟨nat_lit 12000, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.15.0.p0,15") (LocatedTree.node (lo := nat_lit 12001) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 12001) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node
    (lo := nat_lit 12001) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock120 (.ordinary (.before ⟨nat_lit 12100, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.15.0.p00,4") labelsDescBlock121) (.ordinary (.before ⟨nat_lit 12200, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.15.0.p0000,28") (LocatedTree.node (lo := nat_lit 12201) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock122 (.ordinary (.before ⟨nat_lit 12300, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.A.15.0.p00000,6") labelsDescBlock123)) (.ordinary (.before ⟨nat_lit 12400, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.15.1.p,40") (LocatedTree.node (lo := nat_lit 12401) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 12401) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock124 (.ordinary (.before ⟨nat_lit 12500, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.15.1.p00,19") labelsDescBlock125) (.ordinary (.before ⟨nat_lit 12600,
    Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.15.1.p000,53") (LocatedTree.node (lo := nat_lit 12601) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock126 (.ordinary (.before ⟨nat_lit 12700, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.15.1.p00000,31") labelsDescBlock127))))))) (.ordinary (.before ⟨nat_lit 12800, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.2.0.p,0") (LocatedTree.node (lo := nat_lit 12801) (nl := nat_lit 6400) (nr := nat_lit 6399) (LocatedTree.node (lo :=
    nat_lit 12801) (nl := nat_lit 3200) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 12801) (nl := nat_lit 1600) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 12801) (nl := nat_lit 800) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 12801) (nl := nat_lit 400) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 12801) (nl := nat_lit 200) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 12801) (nl := nat_lit 100) (nr := nat_lit 99) labelsDescBlock128 (.ordinary (.before ⟨nat_lit
    12901, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.2.0.p0,45") labelsDescBlock129) (.ordinary (.before ⟨nat_lit 13001, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.2.0.p000,23") (LocatedTree.node (lo := nat_lit 13002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock130 (.ordinary (.before ⟨nat_lit 13101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.2.0.p0000,58") labelsDescBlock131)) (.ordinary (.before ⟨nat_lit 13201, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.A.2.0.p00001,36") (LocatedTree.node (lo := nat_lit 13202) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 13202) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock132 (.ordinary (.before ⟨nat_lit 13301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.2.1.p0,14") labelsDescBlock133) (.ordinary (.before ⟨nat_lit 13401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.2.1.p00,49") (LocatedTree.node (lo := nat_lit 13402) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock134 (.ordinary (.before ⟨nat_lit 13501, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.2.1.p0000,27") labelsDescBlock135))) (.ordinary (.before ⟨nat_lit 13601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.2.1.p00000,61") (LocatedTree.node (lo := nat_lit 13602) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 13602) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 13602) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock136
    (.ordinary (.before ⟨nat_lit 13701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.3.0.p,3") labelsDescBlock137) (.ordinary (.before ⟨nat_lit 13801, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.3.0.p00,18") (LocatedTree.node (lo := nat_lit 13802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock138 (.ordinary (.before ⟨nat_lit 13901, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.3.0.p000,52") labelsDescBlock139)) (.ordinary (.before ⟨nat_lit 14001, Nat.le_of_ble_eq_true
    rfl⟩) .edgeGuide "e,Q6SER.A.3.0.p00000,30") (LocatedTree.node (lo := nat_lit 14002) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 14002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock140 (.ordinary (.before ⟨nat_lit 14101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.3.0.p00001,9") labelsDescBlock141) (.ordinary (.before ⟨nat_lit 14201, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.3.1.p0,43") (LocatedTree.node (lo := nat_lit 14202) (nl := nat_lit 99)
    (nr := nat_lit 99) labelsDescBlock142 (.ordinary (.before ⟨nat_lit 14301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.3.1.p000,21") labelsDescBlock143)))) (.ordinary (.before ⟨nat_lit 14401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.3.1.p0000,56") (LocatedTree.node (lo := nat_lit 14402) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 14402) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 14402) (nl := nat_lit 199) (nr := nat_lit
    199) (LocatedTree.node (lo := nat_lit 14402) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock144 (.ordinary (.before ⟨nat_lit 14501, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.3.1.p00001,34") labelsDescBlock145) (.ordinary (.before ⟨nat_lit 14601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.4.0.p0,12") (LocatedTree.node (lo := nat_lit 14602) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock146 (.ordinary (.before ⟨nat_lit 14701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.A.4.0.p00,47") labelsDescBlock147)) (.ordinary (.before ⟨nat_lit 14801, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.4.0.p0000,25") (LocatedTree.node (lo := nat_lit 14802) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 14802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock148 (.ordinary (.before ⟨nat_lit 14901, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.4.0.p00000,5") labelsDescBlock149) (.ordinary (.before ⟨nat_lit 15001,
    Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.4.1.p,38") (LocatedTree.node (lo := nat_lit 15002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock150 (.ordinary (.before ⟨nat_lit 15101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.4.1.p00,16") labelsDescBlock151))) (.ordinary (.before ⟨nat_lit 15201, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.4.1.p000,50") (LocatedTree.node (lo := nat_lit 15202) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 15202)
    (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 15202) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock152 (.ordinary (.before ⟨nat_lit 15301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.4.1.p00000,29") labelsDescBlock153) (.ordinary (.before ⟨nat_lit 15401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.4.1.p00001,7") (LocatedTree.node (lo := nat_lit 15402) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock154 (.ordinary (.before ⟨nat_lit 15501,
    Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.5.0.p0,41") labelsDescBlock155)) (.ordinary (.before ⟨nat_lit 15601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.5.0.p000,1") (LocatedTree.node (lo := nat_lit 15602) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 15602) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock156 (.ordinary (.before ⟨nat_lit 15701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.5.0.p0000,54") labelsDescBlock157) (.ordinary
    (.before ⟨nat_lit 15801, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.5.0.p00001,32") (LocatedTree.node (lo := nat_lit 15802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock158 (.ordinary (.before ⟨nat_lit 15901, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.5.1.p0,10") labelsDescBlock159))))) (.ordinary (.before ⟨nat_lit 16001, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.5.1.p00,45") (LocatedTree.node (lo := nat_lit 16002) (nl := nat_lit 1599) (nr := nat_lit 1599)
    (LocatedTree.node (lo := nat_lit 16002) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 16002) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 16002) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 16002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock160 (.ordinary (.before ⟨nat_lit 16101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.5.1.p0000,23") labelsDescBlock161) (.ordinary (.before ⟨nat_lit 16201,
    Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.5.1.p00000,58") (LocatedTree.node (lo := nat_lit 16202) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock162 (.ordinary (.before ⟨nat_lit 16301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.6.0.p,36") labelsDescBlock163)) (.ordinary (.before ⟨nat_lit 16401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.6.0.p00,14") (LocatedTree.node (lo := nat_lit 16402) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit
    16402) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock164 (.ordinary (.before ⟨nat_lit 16501, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.6.0.p000,49") labelsDescBlock165) (.ordinary (.before ⟨nat_lit 16601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.6.0.p00000,27") (LocatedTree.node (lo := nat_lit 16602) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock166 (.ordinary (.before ⟨nat_lit 16701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.6.0.p00001,61")
    labelsDescBlock167))) (.ordinary (.before ⟨nat_lit 16801, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.6.1.p0,3") (LocatedTree.node (lo := nat_lit 16802) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 16802) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 16802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock168 (.ordinary (.before ⟨nat_lit 16901, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.6.1.p000,18") labelsDescBlock169)
    (.ordinary (.before ⟨nat_lit 17001, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.6.1.p0000,52") (LocatedTree.node (lo := nat_lit 17002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock170 (.ordinary (.before ⟨nat_lit 17101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.6.1.p00001,30") labelsDescBlock171)) (.ordinary (.before ⟨nat_lit 17201, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.7.0.p,9") (LocatedTree.node (lo := nat_lit 17202) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 17202) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock172 (.ordinary (.before ⟨nat_lit 17301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.7.0.p00,43") labelsDescBlock173) (.ordinary (.before ⟨nat_lit 17401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.7.0.p0000,21") (LocatedTree.node (lo := nat_lit 17402) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock174 (.ordinary (.before ⟨nat_lit 17501, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.A.7.0.p00000,56") labelsDescBlock175)))) (.ordinary (.before ⟨nat_lit 17601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.7.1.p,34") (LocatedTree.node (lo := nat_lit 17602) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 17602) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 17602) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 17602) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock176 (.ordinary (.before
    ⟨nat_lit 17701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.7.1.p00,12") labelsDescBlock177) (.ordinary (.before ⟨nat_lit 17801, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.7.1.p000,47") (LocatedTree.node (lo := nat_lit 17802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock178 (.ordinary (.before ⟨nat_lit 17901, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.7.1.p00000,25") labelsDescBlock179)) (.ordinary (.before ⟨nat_lit 18001, Nat.le_of_ble_eq_true rfl⟩)
    .edgeGuide "e,Q6SER.A.7.1.p00001,5") (LocatedTree.node (lo := nat_lit 18002) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 18002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock180 (.ordinary (.before ⟨nat_lit 18101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.8.0.p0,38") labelsDescBlock181) (.ordinary (.before ⟨nat_lit 18201, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.8.0.p000,16") (LocatedTree.node (lo := nat_lit 18202) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock182 (.ordinary (.before ⟨nat_lit 18301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.8.0.p0000,50") labelsDescBlock183))) (.ordinary (.before ⟨nat_lit 18401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.8.0.p00001,29") (LocatedTree.node (lo := nat_lit 18402) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 18402) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 18402) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock184 (.ordinary (.before ⟨nat_lit 18501, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.8.1.p,7") labelsDescBlock185) (.ordinary (.before ⟨nat_lit 18601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.8.1.p00,41") (LocatedTree.node (lo := nat_lit 18602) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock186 (.ordinary (.before ⟨nat_lit 18701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.8.1.p0000,1") labelsDescBlock187)) (.ordinary (.before ⟨nat_lit 18801,
    Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.8.1.p00000,54") (LocatedTree.node (lo := nat_lit 18802) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 18802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock188 (.ordinary (.before ⟨nat_lit 18901, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.9.0.p,32") labelsDescBlock189) (.ordinary (.before ⟨nat_lit 19001, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.9.0.p00,10") (LocatedTree.node (lo := nat_lit 19002)
    (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock190 (.ordinary (.before ⟨nat_lit 19101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.9.0.p000,45") labelsDescBlock191)))))) (.ordinary (.before ⟨nat_lit 19201, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.9.0.p00000,23") (LocatedTree.node (lo := nat_lit 19202) (nl := nat_lit 3199) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 19202) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 19202) (nl :=
    nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 19202) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 19202) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 19202) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock192 (.ordinary (.before ⟨nat_lit 19301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.9.0.p00001,58") labelsDescBlock193) (.ordinary (.before ⟨nat_lit 19401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.A.9.1.p0,36") (LocatedTree.node (lo := nat_lit 19402) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock194 (.ordinary (.before ⟨nat_lit 19501, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.9.1.p000,14") labelsDescBlock195)) (.ordinary (.before ⟨nat_lit 19601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.9.1.p0000,49") (LocatedTree.node (lo := nat_lit 19602) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 19602) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock196 (.ordinary (.before ⟨nat_lit 19701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.A.9.1.p00001,27") labelsDescBlock197) (.ordinary (.before ⟨nat_lit 19801, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.1.0.p,61") (LocatedTree.node (lo := nat_lit 19802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock198 (.ordinary (.before ⟨nat_lit 19901, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.1.0.p00,3") labelsDescBlock199))) (.ordinary (.before ⟨nat_lit 20001,
    Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.1.0.p0000,18") (LocatedTree.node (lo := nat_lit 20002) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 20002) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 20002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock200 (.ordinary (.before ⟨nat_lit 20101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.1.0.p00000,52") labelsDescBlock201) (.ordinary (.before ⟨nat_lit 20201,
    Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.1.0.p0001,30") (LocatedTree.node (lo := nat_lit 20202) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock202 (.ordinary (.before ⟨nat_lit 20301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.1.0.p00010,9") labelsDescBlock203)) (.ordinary (.before ⟨nat_lit 20401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.10.0.p,43") (LocatedTree.node (lo := nat_lit 20402) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit
    20402) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock204 (.ordinary (.before ⟨nat_lit 20501, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.10.0.p00,21") labelsDescBlock205) (.ordinary (.before ⟨nat_lit 20601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.10.0.p000,56") (LocatedTree.node (lo := nat_lit 20602) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock206 (.ordinary (.before ⟨nat_lit 20701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.10.0.p00000,34")
    labelsDescBlock207)))) (.ordinary (.before ⟨nat_lit 20801, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.10.0.p0001,12") (LocatedTree.node (lo := nat_lit 20802) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 20802) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 20802) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 20802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock208 (.ordinary (.before ⟨nat_lit 20901,
    Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.10.0.p00010,47") labelsDescBlock209) (.ordinary (.before ⟨nat_lit 21001, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.11.0.p,25") (LocatedTree.node (lo := nat_lit 21002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock210 (.ordinary (.before ⟨nat_lit 21101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.11.0.p0,5") labelsDescBlock211)) (.ordinary (.before ⟨nat_lit 21201, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.B.11.0.p000,38") (LocatedTree.node (lo := nat_lit 21202) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 21202) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock212 (.ordinary (.before ⟨nat_lit 21301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.11.0.p00000,16") labelsDescBlock213) (.ordinary (.before ⟨nat_lit 21401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.11.0.p00001,50") (LocatedTree.node (lo := nat_lit 21402) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock214 (.ordinary (.before ⟨nat_lit 21501, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.11.0.p00010,29") labelsDescBlock215))) (.ordinary (.before ⟨nat_lit 21601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.11.0.p00011,7") (LocatedTree.node (lo := nat_lit 21602) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 21602) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 21602) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock216 (.ordinary (.before ⟨nat_lit 21701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.12.0.p0,41") labelsDescBlock217) (.ordinary (.before ⟨nat_lit 21801, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.12.0.p000,1") (LocatedTree.node (lo := nat_lit 21802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock218 (.ordinary (.before ⟨nat_lit 21901, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.12.0.p0000,54") labelsDescBlock219)) (.ordinary (.before ⟨nat_lit 22001,
    Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.12.0.p00001,32") (LocatedTree.node (lo := nat_lit 22002) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 22002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock220 (.ordinary (.before ⟨nat_lit 22101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.12.0.p00010,10") labelsDescBlock221) (.ordinary (.before ⟨nat_lit 22201, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.12.0.p00011,45") (LocatedTree.node (lo :=
    nat_lit 22202) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock222 (.ordinary (.before ⟨nat_lit 22301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.13.0.p0,23") labelsDescBlock223))))) (.ordinary (.before ⟨nat_lit 22401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.13.0.p00,58") (LocatedTree.node (lo := nat_lit 22402) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 22402) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 22402) (nl
    := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 22402) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 22402) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock224 (.ordinary (.before ⟨nat_lit 22501, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.13.0.p0000,36") labelsDescBlock225) (.ordinary (.before ⟨nat_lit 22601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.13.0.p00001,14") (LocatedTree.node (lo := nat_lit 22602) (nl := nat_lit 99) (nr
    := nat_lit 99) labelsDescBlock226 (.ordinary (.before ⟨nat_lit 22701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.13.0.p0001,49") labelsDescBlock227)) (.ordinary (.before ⟨nat_lit 22801, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.13.0.p00011,27") (LocatedTree.node (lo := nat_lit 22802) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 22802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock228 (.ordinary (.before ⟨nat_lit 22901, Nat.le_of_ble_eq_true
    rfl⟩) .edgeGuide "e,Q6SER.B.14.0.p,61") labelsDescBlock229) (.ordinary (.before ⟨nat_lit 23001, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.14.0.p00,3") (LocatedTree.node (lo := nat_lit 23002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock230 (.ordinary (.before ⟨nat_lit 23101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.14.0.p0000,18") labelsDescBlock231))) (.ordinary (.before ⟨nat_lit 23201, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.14.0.p00000,52")
    (LocatedTree.node (lo := nat_lit 23202) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 23202) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 23202) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock232 (.ordinary (.before ⟨nat_lit 23301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.14.0.p0001,30") labelsDescBlock233) (.ordinary (.before ⟨nat_lit 23401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.14.0.p00010,9") (LocatedTree.node
    (lo := nat_lit 23402) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock234 (.ordinary (.before ⟨nat_lit 23501, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.15.0.p,43") labelsDescBlock235)) (.ordinary (.before ⟨nat_lit 23601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.15.0.p00,21") (LocatedTree.node (lo := nat_lit 23602) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 23602) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock236 (.ordinary (.before
    ⟨nat_lit 23701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.15.0.p000,56") labelsDescBlock237) (.ordinary (.before ⟨nat_lit 23801, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.15.0.p00000,34") (LocatedTree.node (lo := nat_lit 23802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock238 (.ordinary (.before ⟨nat_lit 23901, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.15.0.p0001,12") labelsDescBlock239)))) (.ordinary (.before ⟨nat_lit 24001, Nat.le_of_ble_eq_true rfl⟩)
    .edgeGuide "e,Q6SER.B.15.0.p00010,47") (LocatedTree.node (lo := nat_lit 24002) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 24002) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 24002) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 24002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock240 (.ordinary (.before ⟨nat_lit 24101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.2.0.p0,25") labelsDescBlock241) (.ordinary
    (.before ⟨nat_lit 24201, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.2.0.p00,5") (LocatedTree.node (lo := nat_lit 24202) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock242 (.ordinary (.before ⟨nat_lit 24301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.2.0.p0000,38") labelsDescBlock243)) (.ordinary (.before ⟨nat_lit 24401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.2.0.p00001,16") (LocatedTree.node (lo := nat_lit 24402) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 24402) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock244 (.ordinary (.before ⟨nat_lit 24501, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.2.0.p0001,50") labelsDescBlock245) (.ordinary (.before ⟨nat_lit 24601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.2.0.p00011,29") (LocatedTree.node (lo := nat_lit 24602) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock246 (.ordinary (.before ⟨nat_lit 24701, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.B.3.0.p,7") labelsDescBlock247))) (.ordinary (.before ⟨nat_lit 24801, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.3.0.p00,41") (LocatedTree.node (lo := nat_lit 24802) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 24802) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 24802) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock248 (.ordinary (.before ⟨nat_lit 24901, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.3.0.p0000,1")
    labelsDescBlock249) (.ordinary (.before ⟨nat_lit 25001, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.3.0.p00000,54") (LocatedTree.node (lo := nat_lit 25002) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock250 (.ordinary (.before ⟨nat_lit 25101, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.3.0.p0001,32") labelsDescBlock251)) (.ordinary (.before ⟨nat_lit 25201, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.3.0.p00011,10") (LocatedTree.node (lo := nat_lit 25202) (nl :=
    nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 25202) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock252 (.ordinary (.before ⟨nat_lit 25301, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.4.0.p,45") labelsDescBlock253) (.ordinary (.before ⟨nat_lit 25401, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.4.0.p00,23") (LocatedTree.node (lo := nat_lit 25402) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock254 (.ordinary (.before ⟨nat_lit 25501,
    Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.4.0.p000,58") labelsDescBlock255)))))))) (.ordinary (.before ⟨nat_lit 25601, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.4.0.p00000,36") (LocatedTree.node (lo := nat_lit 25602) (nl := nat_lit 12800) (nr := nat_lit 12799) (LocatedTree.node (lo := nat_lit 25602) (nl := nat_lit 6400) (nr := nat_lit 6399) (LocatedTree.node (lo := nat_lit 25602) (nl := nat_lit 3200) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 25602) (nl := nat_lit 1600)
    (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 25602) (nl := nat_lit 800) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 25602) (nl := nat_lit 400) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 25602) (nl := nat_lit 200) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 25602) (nl := nat_lit 100) (nr := nat_lit 99) labelsDescBlock256 (.ordinary (.before ⟨nat_lit 25702, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.4.0.p0001,15") labelsDescBlock257) (.ordinary (.before
    ⟨nat_lit 25802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.4.0.p00010,4") (LocatedTree.node (lo := nat_lit 25803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock258 (.ordinary (.before ⟨nat_lit 25902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.5.0.p,28") labelsDescBlock259)) (.ordinary (.before ⟨nat_lit 26002, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.5.0.p0,6") (LocatedTree.node (lo := nat_lit 26003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo
    := nat_lit 26003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock260 (.ordinary (.before ⟨nat_lit 26102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.5.0.p000,40") labelsDescBlock261) (.ordinary (.before ⟨nat_lit 26202, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.5.0.p00000,19") (LocatedTree.node (lo := nat_lit 26203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock262 (.ordinary (.before ⟨nat_lit 26302, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.5.0.p00001,53")
    labelsDescBlock263))) (.ordinary (.before ⟨nat_lit 26402, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.5.0.p00010,31") (LocatedTree.node (lo := nat_lit 26403) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 26403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 26403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock264 (.ordinary (.before ⟨nat_lit 26502, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.6.0.p,0") labelsDescBlock265)
    (.ordinary (.before ⟨nat_lit 26602, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.6.0.p0,44") (LocatedTree.node (lo := nat_lit 26603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock266 (.ordinary (.before ⟨nat_lit 26702, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.6.0.p000,22") labelsDescBlock267)) (.ordinary (.before ⟨nat_lit 26802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.6.0.p0000,57") (LocatedTree.node (lo := nat_lit 26803) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 26803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock268 (.ordinary (.before ⟨nat_lit 26902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.6.0.p00001,35") labelsDescBlock269) (.ordinary (.before ⟨nat_lit 27002, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.6.0.p00010,13") (LocatedTree.node (lo := nat_lit 27003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock270 (.ordinary (.before ⟨nat_lit 27102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.B.6.0.p00011,48") labelsDescBlock271)))) (.ordinary (.before ⟨nat_lit 27202, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.7.0.p0,26") (LocatedTree.node (lo := nat_lit 27203) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 27203) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 27203) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 27203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock272 (.ordinary (.before
    ⟨nat_lit 27302, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.7.0.p00,60") labelsDescBlock273) (.ordinary (.before ⟨nat_lit 27402, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.7.0.p0000,39") (LocatedTree.node (lo := nat_lit 27403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock274 (.ordinary (.before ⟨nat_lit 27502, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.7.0.p00001,17") labelsDescBlock275)) (.ordinary (.before ⟨nat_lit 27602, Nat.le_of_ble_eq_true rfl⟩)
    .edgeGuide "e,Q6SER.B.7.0.p0001,51") (LocatedTree.node (lo := nat_lit 27603) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 27603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock276 (.ordinary (.before ⟨nat_lit 27702, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.7.0.p00011,2") labelsDescBlock277) (.ordinary (.before ⟨nat_lit 27802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.8.0.p,8") (LocatedTree.node (lo := nat_lit 27803) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock278 (.ordinary (.before ⟨nat_lit 27902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.8.0.p00,42") labelsDescBlock279))) (.ordinary (.before ⟨nat_lit 28002, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.8.0.p0000,20") (LocatedTree.node (lo := nat_lit 28003) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 28003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 28003) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock280 (.ordinary (.before ⟨nat_lit 28102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.8.0.p00000,55") labelsDescBlock281) (.ordinary (.before ⟨nat_lit 28202, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.8.0.p0001,33") (LocatedTree.node (lo := nat_lit 28203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock282 (.ordinary (.before ⟨nat_lit 28302, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.8.0.p00011,11") labelsDescBlock283)) (.ordinary (.before ⟨nat_lit
    28402, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.9.0.p,46") (LocatedTree.node (lo := nat_lit 28403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 28403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock284 (.ordinary (.before ⟨nat_lit 28502, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.9.0.p00,24") labelsDescBlock285) (.ordinary (.before ⟨nat_lit 28602, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.9.0.p000,59") (LocatedTree.node (lo := nat_lit
    28603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock286 (.ordinary (.before ⟨nat_lit 28702, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.9.0.p00000,37") labelsDescBlock287))))) (.ordinary (.before ⟨nat_lit 28802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.9.0.p0001,15") (LocatedTree.node (lo := nat_lit 28803) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 28803) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 28803) (nl :=
    nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 28803) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 28803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock288 (.ordinary (.before ⟨nat_lit 28902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.B.9.0.p00010,4") labelsDescBlock289) (.ordinary (.before ⟨nat_lit 29002, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BAD,28") (LocatedTree.node (lo := nat_lit 29003) (nl := nat_lit 99) (nr := nat_lit
    99) labelsDescBlock290 (.ordinary (.before ⟨nat_lit 29102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p,6") labelsDescBlock291)) (.ordinary (.before ⟨nat_lit 29202, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p00,40") (LocatedTree.node (lo := nat_lit 29203) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 29203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock292 (.ordinary (.before ⟨nat_lit 29302, Nat.le_of_ble_eq_true rfl⟩)
    .edgeGuide "e,Q6SER.BODY.15.0.p0001,19") labelsDescBlock293) (.ordinary (.before ⟨nat_lit 29402, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p00010,53") (LocatedTree.node (lo := nat_lit 29403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock294 (.ordinary (.before ⟨nat_lit 29502, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p0011,31") labelsDescBlock295))) (.ordinary (.before ⟨nat_lit 29602, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p00111,0")
    (LocatedTree.node (lo := nat_lit 29603) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 29603) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 29603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock296 (.ordinary (.before ⟨nat_lit 29702, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p01,44") labelsDescBlock297) (.ordinary (.before ⟨nat_lit 29802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p0100,22")
    (LocatedTree.node (lo := nat_lit 29803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock298 (.ordinary (.before ⟨nat_lit 29902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p01000,57") labelsDescBlock299)) (.ordinary (.before ⟨nat_lit 30002, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p0101,35") (LocatedTree.node (lo := nat_lit 30003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 30003) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock300 (.ordinary (.before ⟨nat_lit 30102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p01011,13") labelsDescBlock301) (.ordinary (.before ⟨nat_lit 30202, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p1,48") (LocatedTree.node (lo := nat_lit 30203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock302 (.ordinary (.before ⟨nat_lit 30302, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p100,26") labelsDescBlock303)))) (.ordinary (.before
    ⟨nat_lit 30402, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p1000,60") (LocatedTree.node (lo := nat_lit 30403) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 30403) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 30403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 30403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock304 (.ordinary (.before ⟨nat_lit 30502, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "e,Q6SER.BODY.15.0.p10001,39") labelsDescBlock305) (.ordinary (.before ⟨nat_lit 30602, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p10010,17") (LocatedTree.node (lo := nat_lit 30603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock306 (.ordinary (.before ⟨nat_lit 30702, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p10011,51") labelsDescBlock307)) (.ordinary (.before ⟨nat_lit 30802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p1010,2")
    (LocatedTree.node (lo := nat_lit 30803) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 30803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock308 (.ordinary (.before ⟨nat_lit 30902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p10100,8") labelsDescBlock309) (.ordinary (.before ⟨nat_lit 31002, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p1011,42") (LocatedTree.node (lo := nat_lit 31003) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock310 (.ordinary (.before ⟨nat_lit 31102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p10111,20") labelsDescBlock311))) (.ordinary (.before ⟨nat_lit 31202, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p11,55") (LocatedTree.node (lo := nat_lit 31203) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 31203) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 31203) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock312 (.ordinary (.before ⟨nat_lit 31302, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p1100,33") labelsDescBlock313) (.ordinary (.before ⟨nat_lit 31402, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p11001,11") (LocatedTree.node (lo := nat_lit 31403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock314 (.ordinary (.before ⟨nat_lit 31502, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p1101,46") labelsDescBlock315)) (.ordinary (.before
    ⟨nat_lit 31602, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p11011,24") (LocatedTree.node (lo := nat_lit 31603) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 31603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock316 (.ordinary (.before ⟨nat_lit 31702, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p111,59") labelsDescBlock317) (.ordinary (.before ⟨nat_lit 31802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p11100,37")
    (LocatedTree.node (lo := nat_lit 31803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock318 (.ordinary (.before ⟨nat_lit 31902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p1111,15") labelsDescBlock319)))))) (.ordinary (.before ⟨nat_lit 32002, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.BODY.15.0.p11110,4") (LocatedTree.node (lo := nat_lit 32003) (nl := nat_lit 3199) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 32003) (nl := nat_lit 1599) (nr := nat_lit 1599)
    (LocatedTree.node (lo := nat_lit 32003) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 32003) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 32003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 32003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock320 (.ordinary (.before ⟨nat_lit 32102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.D0.0.0.p,28") labelsDescBlock321) (.ordinary (.before ⟨nat_lit 32202,
    Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.D0.0.0.p0,6") (LocatedTree.node (lo := nat_lit 32203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock322 (.ordinary (.before ⟨nat_lit 32302, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.D0.0.0.p010,40") labelsDescBlock323)) (.ordinary (.before ⟨nat_lit 32402, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.D0.0.0.p01010,19") (LocatedTree.node (lo := nat_lit 32403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit
    32403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock324 (.ordinary (.before ⟨nat_lit 32502, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.D0.0.0.p01011,53") labelsDescBlock325) (.ordinary (.before ⟨nat_lit 32602, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.D1.0.0.p0,31") (LocatedTree.node (lo := nat_lit 32603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock326 (.ordinary (.before ⟨nat_lit 32702, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.D1.0.0.p010,0")
    labelsDescBlock327))) (.ordinary (.before ⟨nat_lit 32802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.D1.0.0.p0101,44") (LocatedTree.node (lo := nat_lit 32803) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 32803) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 32803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock328 (.ordinary (.before ⟨nat_lit 32902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.D1.0.0.p01011,22")
    labelsDescBlock329) (.ordinary (.before ⟨nat_lit 33002, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.DONE.15.0.p,57") (LocatedTree.node (lo := nat_lit 33003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock330 (.ordinary (.before ⟨nat_lit 33102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.E.15.0.p0,35") labelsDescBlock331)) (.ordinary (.before ⟨nat_lit 33202, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.E.15.0.p001,13") (LocatedTree.node (lo := nat_lit 33203) (nl := nat_lit
    199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 33203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock332 (.ordinary (.before ⟨nat_lit 33302, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.E.15.0.p0010,48") labelsDescBlock333) (.ordinary (.before ⟨nat_lit 33402, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.MARK.0.0.p,26") (LocatedTree.node (lo := nat_lit 33403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock334 (.ordinary (.before ⟨nat_lit 33502, Nat.le_of_ble_eq_true
    rfl⟩) .edgeGuide "e,Q6SER.MARK.0.0.p0,60") labelsDescBlock335)))) (.ordinary (.before ⟨nat_lit 33602, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.MARK.0.0.p000,39") (LocatedTree.node (lo := nat_lit 33603) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 33603) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 33603) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 33603) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock336 (.ordinary (.before ⟨nat_lit 33702, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.MARK.0.0.p00010,17") labelsDescBlock337) (.ordinary (.before ⟨nat_lit 33802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.MARK.0.0.p00011,51") (LocatedTree.node (lo := nat_lit 33803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock338 (.ordinary (.before ⟨nat_lit 33902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.P.15.0.p0,2") labelsDescBlock339)) (.ordinary (.before ⟨nat_lit
    34002, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.P.15.0.p00,8") (LocatedTree.node (lo := nat_lit 34003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 34003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock340 (.ordinary (.before ⟨nat_lit 34102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.P.15.0.p0000,42") labelsDescBlock341) (.ordinary (.before ⟨nat_lit 34202, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.P.15.0.p00001,20") (LocatedTree.node (lo :=
    nat_lit 34203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock342 (.ordinary (.before ⟨nat_lit 34302, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "e,Q6SER.P.15.0.p0001,55") labelsDescBlock343))) (.ordinary (.before ⟨nat_lit 34402, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.BAD,33") (LocatedTree.node (lo := nat_lit 34403) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 34403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 34403) (nl :=
    nat_lit 99) (nr := nat_lit 99) labelsDescBlock344 (.ordinary (.before ⟨nat_lit 34502, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.DONE.b1.seen1.p,11") labelsDescBlock345) (.ordinary (.before ⟨nat_lit 34602, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.E.b0.seen1.p,46") (LocatedTree.node (lo := nat_lit 34603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock346 (.ordinary (.before ⟨nat_lit 34702, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.E.b0.seen1.p00,24")
    labelsDescBlock347)) (.ordinary (.before ⟨nat_lit 34802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.E.b0.seen1.p001,59") (LocatedTree.node (lo := nat_lit 34803) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 34803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock348 (.ordinary (.before ⟨nat_lit 34902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.E.b0.seen1.p00100,37") labelsDescBlock349) (.ordinary (.before ⟨nat_lit 35002, Nat.le_of_ble_eq_true rfl⟩)
    .edgeGuide "o,PROBE6.E.b1.seen1.p0,15") (LocatedTree.node (lo := nat_lit 35003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock350 (.ordinary (.before ⟨nat_lit 35102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.E.b1.seen1.p00,4") labelsDescBlock351))))) (.ordinary (.before ⟨nat_lit 35202, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.E.b1.seen1.p0010,28") (LocatedTree.node (lo := nat_lit 35203) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 35203) (nl :=
    nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 35203) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 35203) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 35203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock352 (.ordinary (.before ⟨nat_lit 35302, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.E.b1.seen1.p00100,6") labelsDescBlock353) (.ordinary (.before ⟨nat_lit 35402, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide
    "o,PROBE6.P.b0.seen1.p0,40") (LocatedTree.node (lo := nat_lit 35403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock354 (.ordinary (.before ⟨nat_lit 35502, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b0.seen1.p000,19") labelsDescBlock355)) (.ordinary (.before ⟨nat_lit 35602, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b0.seen1.p0000,53") (LocatedTree.node (lo := nat_lit 35603) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 35603) (nl := nat_lit 99)
    (nr := nat_lit 99) labelsDescBlock356 (.ordinary (.before ⟨nat_lit 35702, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b0.seen1.p00001,31") labelsDescBlock357) (.ordinary (.before ⟨nat_lit 35802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b0.seen1.p00010,0") (LocatedTree.node (lo := nat_lit 35803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock358 (.ordinary (.before ⟨nat_lit 35902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b1.seen0.p,44") labelsDescBlock359)))
    (.ordinary (.before ⟨nat_lit 36002, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b1.seen0.p00,22") (LocatedTree.node (lo := nat_lit 36003) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 36003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 36003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock360 (.ordinary (.before ⟨nat_lit 36102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b1.seen0.p000,57") labelsDescBlock361) (.ordinary
    (.before ⟨nat_lit 36202, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b1.seen0.p00000,35") (LocatedTree.node (lo := nat_lit 36203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock362 (.ordinary (.before ⟨nat_lit 36302, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b1.seen1.p,13") labelsDescBlock363)) (.ordinary (.before ⟨nat_lit 36402, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b1.seen1.p0,48") (LocatedTree.node (lo := nat_lit 36403) (nl := nat_lit 199) (nr := nat_lit
    199) (LocatedTree.node (lo := nat_lit 36403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock364 (.ordinary (.before ⟨nat_lit 36502, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b1.seen1.p000,26") labelsDescBlock365) (.ordinary (.before ⟨nat_lit 36602, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b1.seen1.p0000,60") (LocatedTree.node (lo := nat_lit 36603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock366 (.ordinary (.before ⟨nat_lit 36702, Nat.le_of_ble_eq_true rfl⟩)
    .edgeGuide "o,PROBE6.P.b1.seen1.p00001,39") labelsDescBlock367)))) (.ordinary (.before ⟨nat_lit 36802, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.P.b1.seen1.p00010,17") (LocatedTree.node (lo := nat_lit 36803) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 36803) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 36803) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 36803) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock368 (.ordinary (.before ⟨nat_lit 36902, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.S.b1.seen0.p,51") labelsDescBlock369) (.ordinary (.before ⟨nat_lit 37002, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.S.b1.seen0.p00,2") (LocatedTree.node (lo := nat_lit 37003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock370 (.ordinary (.before ⟨nat_lit 37102, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.S.b1.seen0.p000,8") labelsDescBlock371)) (.ordinary (.before
    ⟨nat_lit 37202, Nat.le_of_ble_eq_true rfl⟩) .edgeGuide "o,PROBE6.S.b1.seen0.p00010,42") (LocatedTree.node (lo := nat_lit 37203) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 37203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock372 (.ordinary (.before ⟨nat_lit 37302, Nat.le_of_ble_eq_true rfl⟩) .edgeHead "o,31") labelsDescBlock373) (.ordinary (.before ⟨nat_lit 37402, Nat.le_of_ble_eq_true rfl⟩) .edgeLower "e,middle,35") (LocatedTree.node (lo := nat_lit 37403)
    (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock374 (.ordinary (.before ⟨nat_lit 37502, Nat.le_of_ble_eq_true rfl⟩) .edgeLower "o,middle,42") labelsDescBlock375))) (.ordinary (.before ⟨nat_lit 37602, Nat.le_of_ble_eq_true rfl⟩) .guideFork "e,PROBE6.E.b0.seen1.p") (LocatedTree.node (lo := nat_lit 37603) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 37603) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 37603) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock376 (.ordinary (.before ⟨nat_lit 37702, Nat.le_of_ble_eq_true rfl⟩) .guideFork "e,Q6SER.A.13.0.p") labelsDescBlock377) (.ordinary (.before ⟨nat_lit 37802, Nat.le_of_ble_eq_true rfl⟩) .guideFork "e,Q6SER.A.6.1.p00001") (LocatedTree.node (lo := nat_lit 37803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock378 (.ordinary (.before ⟨nat_lit 37902, Nat.le_of_ble_eq_true rfl⟩) .guideFork "e,Q6SER.B.14.0.p0000") labelsDescBlock379)) (.ordinary (.before ⟨nat_lit
    38002, Nat.le_of_ble_eq_true rfl⟩) .guideFork "e,Q6SER.BODY.15.0.p000") (LocatedTree.node (lo := nat_lit 38003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 38003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock380 (.ordinary (.before ⟨nat_lit 38102, Nat.le_of_ble_eq_true rfl⟩) .guideFork "o,PROBE6.P.b0.seen1.p00001") labelsDescBlock381) (.ordinary (.before ⟨nat_lit 38202, Nat.le_of_ble_eq_true rfl⟩) .guideIn "e,Q6SER.A.10.1.p000") (LocatedTree.node (lo :=
    nat_lit 38203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock382 (.ordinary (.before ⟨nat_lit 38302, Nat.le_of_ble_eq_true rfl⟩) .guideIn "e,Q6SER.A.3.1.p0") labelsDescBlock383))))))) (.ordinary (.before ⟨nat_lit 38402, Nat.le_of_ble_eq_true rfl⟩) .guideIn "e,Q6SER.B.10.0.p00011") (LocatedTree.node (lo := nat_lit 38403) (nl := nat_lit 6399) (nr := nat_lit 6399) (LocatedTree.node (lo := nat_lit 38403) (nl := nat_lit 3199) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 38403) (nl :=
    nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 38403) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 38403) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 38403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 38403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock384 (.ordinary (.before ⟨nat_lit 38502, Nat.le_of_ble_eq_true rfl⟩) .guideIn "e,Q6SER.B.6.0.p0001") labelsDescBlock385) (.ordinary
    (.before ⟨nat_lit 38602, Nat.le_of_ble_eq_true rfl⟩) .guideIn "e,Q6SER.E.15.0.p0010") (LocatedTree.node (lo := nat_lit 38603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock386 (.ordinary (.before ⟨nat_lit 38702, Nat.le_of_ble_eq_true rfl⟩) .northBi "e,e:kPROBE6.P.b1.seen1.p00001]]") labelsDescBlock387)) (.ordinary (.before ⟨nat_lit 38802, Nat.le_of_ble_eq_true rfl⟩) .northBi "e,e:kQ6SER.A.15.0.p0000]]") (LocatedTree.node (lo := nat_lit 38803) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 38803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock388 (.ordinary (.before ⟨nat_lit 38902, Nat.le_of_ble_eq_true rfl⟩) .northBi "e,e:kQ6SER.A.8.0.p00]]") labelsDescBlock389) (.ordinary (.before ⟨nat_lit 39002, Nat.le_of_ble_eq_true rfl⟩) .northBi "e,e:kQ6SER.B.2.0.p00]]") (LocatedTree.node (lo := nat_lit 39003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock390 (.ordinary (.before ⟨nat_lit 39102, Nat.le_of_ble_eq_true rfl⟩) .northBi
    "e,e:kQ6SER.BODY.15.0.p1011]]") labelsDescBlock391))) (.ordinary (.before ⟨nat_lit 39202, Nat.le_of_ble_eq_true rfl⟩) .northBranch "e,e:kPROBE6.E.b0.seen1.p00,1]]") (LocatedTree.node (lo := nat_lit 39203) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 39203) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 39203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock392 (.ordinary (.before ⟨nat_lit 39302, Nat.le_of_ble_eq_true rfl⟩) .northBranch
    "e,e:kQ6SER.A.1.1.p0,1]]") labelsDescBlock393) (.ordinary (.before ⟨nat_lit 39402, Nat.le_of_ble_eq_true rfl⟩) .northBranch "e,e:kQ6SER.A.13.0.p00,1]]") (LocatedTree.node (lo := nat_lit 39403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock394 (.ordinary (.before ⟨nat_lit 39502, Nat.le_of_ble_eq_true rfl⟩) .northBranch "e,e:kQ6SER.A.2.1.p000,1]]") labelsDescBlock395)) (.ordinary (.before ⟨nat_lit 39602, Nat.le_of_ble_eq_true rfl⟩) .northBranch "e,e:kQ6SER.A.6.0.p0000,1]]")
    (LocatedTree.node (lo := nat_lit 39603) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 39603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock396 (.ordinary (.before ⟨nat_lit 39702, Nat.le_of_ble_eq_true rfl⟩) .northBranch "e,e:kQ6SER.A.9.1.p00000,1]]") labelsDescBlock397) (.ordinary (.before ⟨nat_lit 39802, Nat.le_of_ble_eq_true rfl⟩) .northBranch "e,e:kQ6SER.B.13.0.p00010,1]]") (LocatedTree.node (lo := nat_lit 39803) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock398 (.ordinary (.before ⟨nat_lit 39902, Nat.le_of_ble_eq_true rfl⟩) .northBranch "e,e:kQ6SER.B.4.0.p00011,1]]") labelsDescBlock399)))) (.ordinary (.before ⟨nat_lit 40002, Nat.le_of_ble_eq_true rfl⟩) .northBranch "e,e:kQ6SER.B.9.0.p00011,1]]") (LocatedTree.node (lo := nat_lit 40003) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 40003) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 40003) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 40003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock400 (.ordinary (.before ⟨nat_lit 40102, Nat.le_of_ble_eq_true rfl⟩) .northBranch "e,e:kQ6SER.D0.0.0.p01,1]]") labelsDescBlock401) (.ordinary (.before ⟨nat_lit 40202, Nat.le_of_ble_eq_true rfl⟩) .northBranch "o,o:kPROBE6.P.b1.seen0.p00000,1]]") (LocatedTree.node (lo := nat_lit 40203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock402 (.ordinary (.before ⟨nat_lit 40302, Nat.le_of_ble_eq_true
    rfl⟩) .northCp "e,e:kQ6SER.A.10.0.p]]") labelsDescBlock403)) (.ordinary (.before ⟨nat_lit 40402, Nat.le_of_ble_eq_true rfl⟩) .northCp "e,e:kQ6SER.A.3.1.p00001]]") (LocatedTree.node (lo := nat_lit 40403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 40403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock404 (.ordinary (.before ⟨nat_lit 40502, Nat.le_of_ble_eq_true rfl⟩) .northCp "e,e:kQ6SER.B.10.0.p00000]]") labelsDescBlock405) (.ordinary (.before ⟨nat_lit
    40602, Nat.le_of_ble_eq_true rfl⟩) .northCp "e,e:kQ6SER.B.6.0.p00001]]") (LocatedTree.node (lo := nat_lit 40603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock406 (.ordinary (.before ⟨nat_lit 40702, Nat.le_of_ble_eq_true rfl⟩) .northCp "e,e:kQ6SER.HEAD]]") labelsDescBlock407))) (.ordinary (.before ⟨nat_lit 40802, Nat.le_of_ble_eq_true rfl⟩) .northD "e,e:kPROBE6.P.b0.seen1.p00001,1]]") (LocatedTree.node (lo := nat_lit 40803) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo
    := nat_lit 40803) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 40803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock408 (.ordinary (.before ⟨nat_lit 40902, Nat.le_of_ble_eq_true rfl⟩) .northD "e,e:kQ6SER.A.10.1.p0000,1]]") labelsDescBlock409) (.ordinary (.before ⟨nat_lit 41002, Nat.le_of_ble_eq_true rfl⟩) .northD "e,e:kQ6SER.A.14.0.p00000,1]]") (LocatedTree.node (lo := nat_lit 41003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock410 (.ordinary (.before
    ⟨nat_lit 41102, Nat.le_of_ble_eq_true rfl⟩) .northD "e,e:kQ6SER.A.3.1.p00001,1]]") labelsDescBlock411)) (.ordinary (.before ⟨nat_lit 41202, Nat.le_of_ble_eq_true rfl⟩) .northD "e,e:kQ6SER.A.7.1.p,1]]") (LocatedTree.node (lo := nat_lit 41203) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 41203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock412 (.ordinary (.before ⟨nat_lit 41302, Nat.le_of_ble_eq_true rfl⟩) .northD "e,e:kQ6SER.B.10.0.p00000,1]]")
    labelsDescBlock413) (.ordinary (.before ⟨nat_lit 41402, Nat.le_of_ble_eq_true rfl⟩) .northD "e,e:kQ6SER.B.15.0.p00000,1]]") (LocatedTree.node (lo := nat_lit 41403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock414 (.ordinary (.before ⟨nat_lit 41502, Nat.le_of_ble_eq_true rfl⟩) .northD "e,e:kQ6SER.B.6.0.p00001,1]]") labelsDescBlock415))))) (.ordinary (.before ⟨nat_lit 41602, Nat.le_of_ble_eq_true rfl⟩) .northD "e,e:kQ6SER.BODY.15.0.p1,1]]") (LocatedTree.node (lo := nat_lit 41603) (nl
    := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 41603) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 41603) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 41603) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 41603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock416 (.ordinary (.before ⟨nat_lit 41702, Nat.le_of_ble_eq_true rfl⟩) .northD "e,e:kQ6SER.MARK.0.0.p0001,1]]") labelsDescBlock417)
    (.ordinary (.before ⟨nat_lit 41802, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kPROBE6.BAD,0,0,e:kPROBE6.BAD,1]]") (LocatedTree.node (lo := nat_lit 41803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock418 (.ordinary (.before ⟨nat_lit 41902, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kPROBE6.P.b1.seen0.p,0,0,e:kPROBE6.P.b1.seen0.p0,1]]") labelsDescBlock419)) (.ordinary (.before ⟨nat_lit 42002, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop
    "e,e:kQ6SER.A.1.0.p000,0,0,e:kQ6SER.A.1.0.p0000,1]]") (LocatedTree.node (lo := nat_lit 42003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 42003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock420 (.ordinary (.before ⟨nat_lit 42102, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.A.11.0.p,0,0,e:kQ6SER.A.11.0.p0,1]]") labelsDescBlock421) (.ordinary (.before ⟨nat_lit 42202, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop
    "e,e:kQ6SER.A.12.1.p0000,0,1,e:kQ6SER.A.12.1.p00000,1]]") (LocatedTree.node (lo := nat_lit 42203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock422 (.ordinary (.before ⟨nat_lit 42302, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.A.14.1.p0,0,0,e:kQ6SER.A.14.1.p00,1]]") labelsDescBlock423))) (.ordinary (.before ⟨nat_lit 42402, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.A.2.0.p00000,0,0,e:kQ6SER.B.2.0.p,1]]") (LocatedTree.node (lo := nat_lit 42403) (nl := nat_lit 399)
    (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 42403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 42403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock424 (.ordinary (.before ⟨nat_lit 42502, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.A.4.0.p00,0,0,e:kQ6SER.A.4.0.p000,1]]") labelsDescBlock425) (.ordinary (.before ⟨nat_lit 42602, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.A.5.1.p00001,0,0,e:kQ6SER.B.5.0.p,1]]") (LocatedTree.node (lo
    := nat_lit 42603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock426 (.ordinary (.before ⟨nat_lit 42702, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.A.7.1.p000,0,0,e:kQ6SER.A.7.1.p0000,1]]") labelsDescBlock427)) (.ordinary (.before ⟨nat_lit 42802, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.A.9.1.p,0,0,e:kQ6SER.A.9.1.p0,1]]") (LocatedTree.node (lo := nat_lit 42803) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 42803) (nl := nat_lit 99) (nr
    := nat_lit 99) labelsDescBlock428 (.ordinary (.before ⟨nat_lit 42902, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.B.10.0.p00010,0,0,e:kQ6SER.B.11.0.p,1]]") labelsDescBlock429) (.ordinary (.before ⟨nat_lit 43002, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.B.13.0.p000,0,0,e:kQ6SER.B.13.0.p0000,1]]") (LocatedTree.node (lo := nat_lit 43003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock430 (.ordinary (.before ⟨nat_lit 43102, Nat.le_of_ble_eq_true rfl⟩)
    .northEvenDrop "e,e:kQ6SER.B.15.0.p00010,0,0,e:kQ6SER.BODY.15.0.p,1]]") labelsDescBlock431)))) (.ordinary (.before ⟨nat_lit 43202, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.B.4.0.p0000,0,0,e:kQ6SER.B.4.0.p00000,1]]") (LocatedTree.node (lo := nat_lit 43203) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 43203) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 43203) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit
    43203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock432 (.ordinary (.before ⟨nat_lit 43302, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.B.6.0.p00011,0,0,e:kQ6SER.B.7.0.p,1]]") labelsDescBlock433) (.ordinary (.before ⟨nat_lit 43402, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.B.9.0.p0000,0,0,e:kQ6SER.B.9.0.p00000,1]]") (LocatedTree.node (lo := nat_lit 43403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock434 (.ordinary (.before ⟨nat_lit 43502,
    Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.BODY.15.0.p1000,0,0,e:kQ6SER.BODY.15.0.p10000,1]]") labelsDescBlock435)) (.ordinary (.before ⟨nat_lit 43602, Nat.le_of_ble_eq_true rfl⟩) .northEvenDrop "e,e:kQ6SER.BODY.15.0.p1111,0,0,e:kQ6SER.BODY.15.0.p11110,1]]") (LocatedTree.node (lo := nat_lit 43603) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 43603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock436 (.ordinary (.before ⟨nat_lit 43702,
    Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kPROBE6.BAD,0,0,e:kPROBE6.BAD,1]]") labelsDescBlock437) (.ordinary (.before ⟨nat_lit 43802, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kPROBE6.P.b1.seen0.p,0,0,e:kPROBE6.P.b1.seen0.p0,1]]") (LocatedTree.node (lo := nat_lit 43803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock438 (.ordinary (.before ⟨nat_lit 43902, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.A.1.0.p000,0,0,e:kQ6SER.A.1.0.p0000,1]]") labelsDescBlock439)))
    (.ordinary (.before ⟨nat_lit 44002, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.A.11.0.p,0,0,e:kQ6SER.A.11.0.p0,1]]") (LocatedTree.node (lo := nat_lit 44003) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 44003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 44003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock440 (.ordinary (.before ⟨nat_lit 44102, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog
    "e,e:kQ6SER.A.12.1.p0000,0,1,e:kQ6SER.A.12.1.p00000,1]]") labelsDescBlock441) (.ordinary (.before ⟨nat_lit 44202, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.A.14.1.p0,0,0,e:kQ6SER.A.14.1.p00,1]]") (LocatedTree.node (lo := nat_lit 44203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock442 (.ordinary (.before ⟨nat_lit 44302, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.A.2.0.p00000,0,0,e:kQ6SER.B.2.0.p,1]]") labelsDescBlock443)) (.ordinary (.before ⟨nat_lit 44402,
    Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.A.4.0.p00,0,0,e:kQ6SER.A.4.0.p000,1]]") (LocatedTree.node (lo := nat_lit 44403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 44403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock444 (.ordinary (.before ⟨nat_lit 44502, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.A.5.1.p00001,0,0,e:kQ6SER.B.5.0.p,1]]") labelsDescBlock445) (.ordinary (.before ⟨nat_lit 44602, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog
    "e,e:kQ6SER.A.7.1.p000,0,0,e:kQ6SER.A.7.1.p0000,1]]") (LocatedTree.node (lo := nat_lit 44603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock446 (.ordinary (.before ⟨nat_lit 44702, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.A.9.1.p,0,0,e:kQ6SER.A.9.1.p0,1]]") labelsDescBlock447)))))) (.ordinary (.before ⟨nat_lit 44802, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.B.10.0.p00010,0,0,e:kQ6SER.B.11.0.p,1]]") (LocatedTree.node (lo := nat_lit 44803) (nl := nat_lit 3199) (nr
    := nat_lit 3199) (LocatedTree.node (lo := nat_lit 44803) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 44803) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 44803) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 44803) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 44803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock448 (.ordinary (.before ⟨nat_lit 44902, Nat.le_of_ble_eq_true rfl⟩)
    .northEvenJog "e,e:kQ6SER.B.13.0.p000,0,0,e:kQ6SER.B.13.0.p0000,1]]") labelsDescBlock449) (.ordinary (.before ⟨nat_lit 45002, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.B.15.0.p00010,0,0,e:kQ6SER.BODY.15.0.p,1]]") (LocatedTree.node (lo := nat_lit 45003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock450 (.ordinary (.before ⟨nat_lit 45102, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.B.4.0.p0000,0,0,e:kQ6SER.B.4.0.p00000,1]]") labelsDescBlock451)) (.ordinary (.before
    ⟨nat_lit 45202, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.B.6.0.p00011,0,0,e:kQ6SER.B.7.0.p,1]]") (LocatedTree.node (lo := nat_lit 45203) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 45203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock452 (.ordinary (.before ⟨nat_lit 45302, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.B.9.0.p0000,0,0,e:kQ6SER.B.9.0.p00000,1]]") labelsDescBlock453) (.ordinary (.before ⟨nat_lit 45402, Nat.le_of_ble_eq_true
    rfl⟩) .northEvenJog "e,e:kQ6SER.BODY.15.0.p1000,0,0,e:kQ6SER.BODY.15.0.p10000,1]]") (LocatedTree.node (lo := nat_lit 45403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock454 (.ordinary (.before ⟨nat_lit 45502, Nat.le_of_ble_eq_true rfl⟩) .northEvenJog "e,e:kQ6SER.BODY.15.0.p1111,0,0,e:kQ6SER.BODY.15.0.p11110,1]]") labelsDescBlock455))) (.ordinary (.before ⟨nat_lit 45602, Nat.le_of_ble_eq_true rfl⟩) .northLn "e,e:kPROBE6.BAD,1]]") (LocatedTree.node (lo := nat_lit 45603) (nl := nat_lit
    399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 45603) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 45603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock456 (.ordinary (.before ⟨nat_lit 45702, Nat.le_of_ble_eq_true rfl⟩) .northLn "e,e:kQ6SER.A.1.0.p000,1]]") labelsDescBlock457) (.ordinary (.before ⟨nat_lit 45802, Nat.le_of_ble_eq_true rfl⟩) .northLn "e,e:kQ6SER.A.12.1.p0000,1]]") (LocatedTree.node (lo := nat_lit 45803) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock458 (.ordinary (.before ⟨nat_lit 45902, Nat.le_of_ble_eq_true rfl⟩) .northLn "e,e:kQ6SER.A.2.0.p00000,1]]") labelsDescBlock459)) (.ordinary (.before ⟨nat_lit 46002, Nat.le_of_ble_eq_true rfl⟩) .northLn "e,e:kQ6SER.A.5.1.p00001,1]]") (LocatedTree.node (lo := nat_lit 46003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 46003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock460 (.ordinary (.before ⟨nat_lit 46102, Nat.le_of_ble_eq_true
    rfl⟩) .northLn "e,e:kQ6SER.A.9.1.p,1]]") labelsDescBlock461) (.ordinary (.before ⟨nat_lit 46202, Nat.le_of_ble_eq_true rfl⟩) .northLn "e,e:kQ6SER.B.13.0.p000,1]]") (LocatedTree.node (lo := nat_lit 46203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock462 (.ordinary (.before ⟨nat_lit 46302, Nat.le_of_ble_eq_true rfl⟩) .northLn "e,e:kQ6SER.B.4.0.p0000,1]]") labelsDescBlock463)))) (.ordinary (.before ⟨nat_lit 46402, Nat.le_of_ble_eq_true rfl⟩) .northLn "e,e:kQ6SER.B.9.0.p0000,1]]")
    (LocatedTree.node (lo := nat_lit 46403) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 46403) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 46403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 46403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock464 (.ordinary (.before ⟨nat_lit 46502, Nat.le_of_ble_eq_true rfl⟩) .northLn "e,e:kQ6SER.BODY.15.0.p1111,1]]") labelsDescBlock465) (.ordinary (.before ⟨nat_lit 46602,
    Nat.le_of_ble_eq_true rfl⟩) .northLn "o,o:kPROBE6.P.b1.seen0.p,1]]") (LocatedTree.node (lo := nat_lit 46603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock466 (.ordinary (.before ⟨nat_lit 46702, Nat.le_of_ble_eq_true rfl⟩) .loEvenProbe "E.b1.seen1.p00100,1]]") labelsDescBlock467)) (.ordinary (.before ⟨nat_lit 46802, Nat.le_of_ble_eq_true rfl⟩) .loEvenProbe "P.b1.seen1.p00010,0]]") (LocatedTree.node (lo := nat_lit 46803) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo :=
    nat_lit 46803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock468 (.ordinary (.before ⟨nat_lit 46902, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "A.10.0.p0000,0]]") labelsDescBlock469) (.ordinary (.before ⟨nat_lit 47002, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "A.12.0.p0,0]]") (LocatedTree.node (lo := nat_lit 47003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock470 (.ordinary (.before ⟨nat_lit 47102, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "A.13.1.p00000,0]]")
    labelsDescBlock471))) (.ordinary (.before ⟨nat_lit 47202, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "A.15.1.p00,0]]") (LocatedTree.node (lo := nat_lit 47203) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 47203) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 47203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock472 (.ordinary (.before ⟨nat_lit 47302, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "A.3.0.p00001,0]]") labelsDescBlock473)
    (.ordinary (.before ⟨nat_lit 47402, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "A.5.0.p000,0]]") (LocatedTree.node (lo := nat_lit 47403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock474 (.ordinary (.before ⟨nat_lit 47502, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "A.7.0.p,0]]") labelsDescBlock475)) (.ordinary (.before ⟨nat_lit 47602, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "A.8.1.p0000,0]]") (LocatedTree.node (lo := nat_lit 47603) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 47603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock476 (.ordinary (.before ⟨nat_lit 47702, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "B.1.0.p00010,0]]") labelsDescBlock477) (.ordinary (.before ⟨nat_lit 47802, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "B.12.0.p000,0]]") (LocatedTree.node (lo := nat_lit 47803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock478 (.ordinary (.before ⟨nat_lit 47902, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial
    "B.14.0.p00010,0]]") labelsDescBlock479))))) (.ordinary (.before ⟨nat_lit 48002, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "B.3.0.p0000,0]]") (LocatedTree.node (lo := nat_lit 48003) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 48003) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 48003) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 48003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 48003)
    (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock480 (.ordinary (.before ⟨nat_lit 48102, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "B.5.0.p00011,0]]") labelsDescBlock481) (.ordinary (.before ⟨nat_lit 48202, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "B.8.0.p0000,0]]") (LocatedTree.node (lo := nat_lit 48203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock482 (.ordinary (.before ⟨nat_lit 48302, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "BODY.15.0.p00111,2]]") labelsDescBlock483))
    (.ordinary (.before ⟨nat_lit 48402, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "BODY.15.0.p11,2]]") (LocatedTree.node (lo := nat_lit 48403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 48403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock484 (.ordinary (.before ⟨nat_lit 48502, Nat.le_of_ble_eq_true rfl⟩) .loEvenSerial "D1.0.0.p010,2]]") labelsDescBlock485) (.ordinary (.before ⟨nat_lit 48602, Nat.le_of_ble_eq_true rfl⟩) .loOddProbe "P.b0.seen1.p00000,0]]")
    (LocatedTree.node (lo := nat_lit 48603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock486 (.ordinary (.before ⟨nat_lit 48702, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.DONE.b0.seen1.p,1,1,e:kPROBE6.BAD,0]]") labelsDescBlock487))) (.ordinary (.before ⟨nat_lit 48802, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.E.b0.seen1.p0,1,1,e:kPROBE6.BAD,8]]") (LocatedTree.node (lo := nat_lit 48803) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 48803) (nl :=
    nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 48803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock488 (.ordinary (.before ⟨nat_lit 48902, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.E.b0.seen1.p00100,0,0,e:kPROBE6.DONE.b0.seen1.p,17]]") labelsDescBlock489) (.ordinary (.before ⟨nat_lit 49002, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.E.b1.seen1.p00,1,1,e:kPROBE6.E.b1.seen1.p001,0]]") (LocatedTree.node (lo := nat_lit 49003) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock490 (.ordinary (.before ⟨nat_lit 49102, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.E.b1.seen1.p00100,1,1,e:kPROBE6.BAD,8]]") labelsDescBlock491)) (.ordinary (.before ⟨nat_lit 49202, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.P.b0.seen1.p00,0,0,e:kPROBE6.P.b0.seen1.p000,17]]") (LocatedTree.node (lo := nat_lit 49203) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 49203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock492
    (.ordinary (.before ⟨nat_lit 49302, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.P.b0.seen1.p00000,1,1,e:kPROBE6.BAD,0]]") labelsDescBlock493) (.ordinary (.before ⟨nat_lit 49402, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.P.b0.seen1.p00010,1,1,e:kPROBE6.BAD,8]]") (LocatedTree.node (lo := nat_lit 49403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock494 (.ordinary (.before ⟨nat_lit 49502, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "e,e:kPROBE6.P.b1.seen0.p000,0,0,e:kPROBE6.P.b1.seen0.p0000,17]]") labelsDescBlock495)))) (.ordinary (.before ⟨nat_lit 49602, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.P.b1.seen0.p00001,1,1,e:kPROBE6.BAD,0]]") (LocatedTree.node (lo := nat_lit 49603) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 49603) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 49603) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 49603) (nl :=
    nat_lit 99) (nr := nat_lit 99) labelsDescBlock496 (.ordinary (.before ⟨nat_lit 49702, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.P.b1.seen1.p00,1,1,e:kPROBE6.BAD,8]]") labelsDescBlock497) (.ordinary (.before ⟨nat_lit 49802, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.P.b1.seen1.p00001,0,0,e:kPROBE6.P.b0.seen1.p,17]]") (LocatedTree.node (lo := nat_lit 49803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock498 (.ordinary (.before ⟨nat_lit 49902, Nat.le_of_ble_eq_true rfl⟩)
    .northNp "e,e:kPROBE6.S.b1.seen0.p,1,1,e:kPROBE6.BAD,0]]") labelsDescBlock499)) (.ordinary (.before ⟨nat_lit 50002, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kPROBE6.S.b1.seen0.p000,1,1,e:kPROBE6.S.b1.seen0.p0001,8]]") (LocatedTree.node (lo := nat_lit 50003) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 50003) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock500 (.ordinary (.before ⟨nat_lit 50102, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "e,e:kQ6SER.A.1.0.p0,0,0,e:kQ6SER.A.1.0.p00,17]]") labelsDescBlock501) (.ordinary (.before ⟨nat_lit 50202, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.1.0.p0000,1,0,e:kQ6SER.A.1.0.p00001,0]]") (LocatedTree.node (lo := nat_lit 50203) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock502 (.ordinary (.before ⟨nat_lit 50302, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.1.1.p,1,1,e:kQ6SER.BAD,6]]") labelsDescBlock503))) (.ordinary (.before ⟨nat_lit 50402, Nat.le_of_ble_eq_true
    rfl⟩) .northNp "e,e:kQ6SER.A.1.1.p0000,0,1,e:kQ6SER.A.1.1.p00000,15]]") (LocatedTree.node (lo := nat_lit 50403) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 50403) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 50403) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock504 (.ordinary (.before ⟨nat_lit 50502, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.10.0.p,1,1,e:kQ6SER.BAD,0]]") labelsDescBlock505) (.ordinary (.before ⟨nat_lit
    50602, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.10.0.p000,1,1,e:kQ6SER.BAD,8]]") (LocatedTree.node (lo := nat_lit 50603) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock506 (.ordinary (.before ⟨nat_lit 50702, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.10.1.p,0,0,e:kQ6SER.A.10.1.p0,15]]") labelsDescBlock507)) (.ordinary (.before ⟨nat_lit 50802, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.10.1.p000,0,0,e:kQ6SER.A.10.1.p0000,8]]") (LocatedTree.node (lo := nat_lit
    50803) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 50803) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock508 (.ordinary (.before ⟨nat_lit 50902, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.10.1.p00001,1,1,e:kQ6SER.BAD,8]]") labelsDescBlock509) (.ordinary (.before ⟨nat_lit 51002, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.11.0.p000,0,0,e:kQ6SER.A.11.0.p0000,17]]") (LocatedTree.node (lo := nat_lit 51003) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock510 (.ordinary (.before ⟨nat_lit 51102, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.11.0.p00001,0,0,e:kQ6SER.B.11.0.p,8]]") labelsDescBlock511))))))))) (.ordinary (.before ⟨nat_lit 51202, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.11.1.p00,1,1,e:kQ6SER.BAD,6]]") (LocatedTree.node (lo := nat_lit 51203) (nl := nat_lit 25601) (nr := nat_lit 25600) (LocatedTree.node (lo := nat_lit 51203) (nl := nat_lit 12800) (nr := nat_lit 12800) (LocatedTree.node (lo := nat_lit 51203)
    (nl := nat_lit 6400) (nr := nat_lit 6399) (LocatedTree.node (lo := nat_lit 51203) (nl := nat_lit 3200) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 51203) (nl := nat_lit 1600) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 51203) (nl := nat_lit 800) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 51203) (nl := nat_lit 400) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 51203) (nl := nat_lit 200) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 51203) (nl := nat_lit 100)
    (nr := nat_lit 99) labelsDescBlock512 (.ordinary (.before ⟨nat_lit 51303, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.11.1.p00001,0,0,e:kQ6SER.B.11.0.p,1]]") labelsDescBlock513) (.ordinary (.before ⟨nat_lit 51403, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.12.0.p00,1,1,e:kQ6SER.BAD,10]]") (LocatedTree.node (lo := nat_lit 51404) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock514 (.ordinary (.before ⟨nat_lit 51503, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "e,e:kQ6SER.A.12.0.p00000,1,1,e:kQ6SER.BAD,7]]") labelsDescBlock515)) (.ordinary (.before ⟨nat_lit 51603, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.12.1.p00,0,0,e:kQ6SER.A.12.1.p000,16]]") (LocatedTree.node (lo := nat_lit 51604) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 51604) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock516 (.ordinary (.before ⟨nat_lit 51703, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.12.1.p00000,1,1,e:kQ6SER.BAD,10]]")
    labelsDescBlock517) (.ordinary (.before ⟨nat_lit 51803, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.13.0.p0,1,1,e:kQ6SER.BAD,9]]") (LocatedTree.node (lo := nat_lit 51804) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock518 (.ordinary (.before ⟨nat_lit 51903, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.13.0.p00000,0,0,e:kQ6SER.B.13.0.p,16]]") labelsDescBlock519))) (.ordinary (.before ⟨nat_lit 52003, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "e,e:kQ6SER.A.13.1.p0,0,0,e:kQ6SER.A.13.1.p00,9]]") (LocatedTree.node (lo := nat_lit 52004) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 52004) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 52004) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock520 (.ordinary (.before ⟨nat_lit 52103, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.13.1.p0000,1,1,e:kQ6SER.A.13.1.p00001,9]]") labelsDescBlock521) (.ordinary (.before ⟨nat_lit 52203,
    Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.14.0.p0,0,0,e:kQ6SER.A.14.0.p00,1]]") (LocatedTree.node (lo := nat_lit 52204) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock522 (.ordinary (.before ⟨nat_lit 52303, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.14.0.p0000,1,0,e:kQ6SER.A.14.0.p00001,10]]") labelsDescBlock523)) (.ordinary (.before ⟨nat_lit 52403, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.14.1.p,1,1,e:kQ6SER.BAD,7]]") (LocatedTree.node (lo := nat_lit 52404)
    (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 52404) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock524 (.ordinary (.before ⟨nat_lit 52503, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.14.1.p0000,0,1,e:kQ6SER.A.14.1.p00000,1]]") labelsDescBlock525) (.ordinary (.before ⟨nat_lit 52603, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.15.0.p,1,1,e:kQ6SER.BAD,10]]") (LocatedTree.node (lo := nat_lit 52604) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock526 (.ordinary (.before ⟨nat_lit 52703, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.15.0.p000,1,1,e:kQ6SER.BAD,9]]") labelsDescBlock527)))) (.ordinary (.before ⟨nat_lit 52803, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.15.1.p,0,0,e:kQ6SER.A.15.1.p0,16]]") (LocatedTree.node (lo := nat_lit 52804) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 52804) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 52804) (nl := nat_lit
    199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 52804) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock528 (.ordinary (.before ⟨nat_lit 52903, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.15.1.p000,0,0,e:kQ6SER.A.15.1.p0000,9]]") labelsDescBlock529) (.ordinary (.before ⟨nat_lit 53003, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.15.1.p00001,1,1,e:kQ6SER.BAD,9]]") (LocatedTree.node (lo := nat_lit 53004) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock530 (.ordinary
    (.before ⟨nat_lit 53103, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.2.0.p000,0,0,e:kQ6SER.A.2.0.p0000,1]]") labelsDescBlock531)) (.ordinary (.before ⟨nat_lit 53203, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.2.0.p00001,0,0,e:kQ6SER.B.2.0.p,9]]") (LocatedTree.node (lo := nat_lit 53204) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 53204) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock532 (.ordinary (.before ⟨nat_lit 53303, Nat.le_of_ble_eq_true
    rfl⟩) .northNp "e,e:kQ6SER.A.2.1.p00,1,1,e:kQ6SER.BAD,7]]") labelsDescBlock533) (.ordinary (.before ⟨nat_lit 53403, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.2.1.p00001,0,0,e:kQ6SER.B.2.0.p,1]]") (LocatedTree.node (lo := nat_lit 53404) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock534 (.ordinary (.before ⟨nat_lit 53503, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.3.0.p00,1,1,e:kQ6SER.BAD,10]]") labelsDescBlock535))) (.ordinary (.before ⟨nat_lit 53603,
    Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.3.0.p00000,1,1,e:kQ6SER.BAD,7]]") (LocatedTree.node (lo := nat_lit 53604) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 53604) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 53604) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock536 (.ordinary (.before ⟨nat_lit 53703, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.3.1.p00,0,0,e:kQ6SER.A.3.1.p000,16]]") labelsDescBlock537) (.ordinary
    (.before ⟨nat_lit 53803, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.3.1.p00000,1,1,e:kQ6SER.BAD,10]]") (LocatedTree.node (lo := nat_lit 53804) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock538 (.ordinary (.before ⟨nat_lit 53903, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.4.0.p0,1,1,e:kQ6SER.BAD,9]]") labelsDescBlock539)) (.ordinary (.before ⟨nat_lit 54003, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.4.0.p00000,0,0,e:kQ6SER.B.4.0.p,16]]") (LocatedTree.node (lo :=
    nat_lit 54004) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 54004) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock540 (.ordinary (.before ⟨nat_lit 54103, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.4.1.p0,0,0,e:kQ6SER.A.4.1.p00,9]]") labelsDescBlock541) (.ordinary (.before ⟨nat_lit 54203, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.4.1.p0000,1,1,e:kQ6SER.A.4.1.p00001,9]]") (LocatedTree.node (lo := nat_lit 54204) (nl := nat_lit 99) (nr := nat_lit
    99) labelsDescBlock542 (.ordinary (.before ⟨nat_lit 54303, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.5.0.p0,0,0,e:kQ6SER.A.5.0.p00,1]]") labelsDescBlock543))))) (.ordinary (.before ⟨nat_lit 54403, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.5.0.p0000,1,0,e:kQ6SER.A.5.0.p00001,10]]") (LocatedTree.node (lo := nat_lit 54404) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 54404) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit
    54404) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 54404) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 54404) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock544 (.ordinary (.before ⟨nat_lit 54503, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.5.1.p,1,1,e:kQ6SER.BAD,7]]") labelsDescBlock545) (.ordinary (.before ⟨nat_lit 54603, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.5.1.p0000,0,1,e:kQ6SER.A.5.1.p00000,1]]")
    (LocatedTree.node (lo := nat_lit 54604) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock546 (.ordinary (.before ⟨nat_lit 54703, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.6.0.p,1,1,e:kQ6SER.BAD,10]]") labelsDescBlock547)) (.ordinary (.before ⟨nat_lit 54803, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.6.0.p000,1,1,e:kQ6SER.BAD,9]]") (LocatedTree.node (lo := nat_lit 54804) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 54804) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock548 (.ordinary (.before ⟨nat_lit 54903, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.6.1.p,0,0,e:kQ6SER.A.6.1.p0,16]]") labelsDescBlock549) (.ordinary (.before ⟨nat_lit 55003, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.6.1.p000,0,0,e:kQ6SER.A.6.1.p0000,9]]") (LocatedTree.node (lo := nat_lit 55004) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock550 (.ordinary (.before ⟨nat_lit 55103, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "e,e:kQ6SER.A.6.1.p00001,1,1,e:kQ6SER.BAD,9]]") labelsDescBlock551))) (.ordinary (.before ⟨nat_lit 55203, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.7.0.p000,0,0,e:kQ6SER.A.7.0.p0000,1]]") (LocatedTree.node (lo := nat_lit 55204) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 55204) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 55204) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock552 (.ordinary (.before ⟨nat_lit 55303,
    Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.7.0.p00001,0,0,e:kQ6SER.B.7.0.p,9]]") labelsDescBlock553) (.ordinary (.before ⟨nat_lit 55403, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.7.1.p00,1,1,e:kQ6SER.BAD,7]]") (LocatedTree.node (lo := nat_lit 55404) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock554 (.ordinary (.before ⟨nat_lit 55503, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.7.1.p00001,0,0,e:kQ6SER.B.7.0.p,1]]") labelsDescBlock555)) (.ordinary (.before
    ⟨nat_lit 55603, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.8.0.p00,1,1,e:kQ6SER.BAD,10]]") (LocatedTree.node (lo := nat_lit 55604) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 55604) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock556 (.ordinary (.before ⟨nat_lit 55703, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.8.0.p00000,1,1,e:kQ6SER.BAD,7]]") labelsDescBlock557) (.ordinary (.before ⟨nat_lit 55803, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "e,e:kQ6SER.A.8.1.p00,0,0,e:kQ6SER.A.8.1.p000,16]]") (LocatedTree.node (lo := nat_lit 55804) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock558 (.ordinary (.before ⟨nat_lit 55903, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.8.1.p00000,1,1,e:kQ6SER.BAD,10]]") labelsDescBlock559)))) (.ordinary (.before ⟨nat_lit 56003, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.9.0.p0,1,1,e:kQ6SER.BAD,9]]") (LocatedTree.node (lo := nat_lit 56004) (nl := nat_lit 799) (nr := nat_lit 799)
    (LocatedTree.node (lo := nat_lit 56004) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 56004) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 56004) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock560 (.ordinary (.before ⟨nat_lit 56103, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.9.0.p00000,0,0,e:kQ6SER.B.9.0.p,16]]") labelsDescBlock561) (.ordinary (.before ⟨nat_lit 56203, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "e,e:kQ6SER.A.9.1.p0,0,0,e:kQ6SER.A.9.1.p00,9]]") (LocatedTree.node (lo := nat_lit 56204) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock562 (.ordinary (.before ⟨nat_lit 56303, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.A.9.1.p0000,1,1,e:kQ6SER.A.9.1.p00001,9]]") labelsDescBlock563)) (.ordinary (.before ⟨nat_lit 56403, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.1.0.p0,0,0,e:kQ6SER.B.1.0.p00,1]]") (LocatedTree.node (lo := nat_lit 56404) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 56404) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock564 (.ordinary (.before ⟨nat_lit 56503, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.1.0.p0000,1,1,e:kQ6SER.B.1.0.p00001,10]]") labelsDescBlock565) (.ordinary (.before ⟨nat_lit 56603, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.1.0.p0001,1,0,e:kQ6SER.B.1.0.p00011,7]]") (LocatedTree.node (lo := nat_lit 56604) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock566 (.ordinary (.before
    ⟨nat_lit 56703, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.10.0.p0,0,0,e:kQ6SER.B.10.0.p00,16]]") labelsDescBlock567))) (.ordinary (.before ⟨nat_lit 56803, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.10.0.p0000,0,0,e:kQ6SER.B.10.0.p00000,9]]") (LocatedTree.node (lo := nat_lit 56804) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 56804) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 56804) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock568 (.ordinary (.before ⟨nat_lit 56903, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.10.0.p0001,1,0,e:kQ6SER.B.10.0.p00011,5]]") labelsDescBlock569) (.ordinary (.before ⟨nat_lit 57003, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.11.0.p0,0,0,e:kQ6SER.B.11.0.p00,14]]") (LocatedTree.node (lo := nat_lit 57004) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock570 (.ordinary (.before ⟨nat_lit 57103, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "e,e:kQ6SER.B.11.0.p0000,0,0,e:kQ6SER.B.11.0.p00000,7]]") labelsDescBlock571)) (.ordinary (.before ⟨nat_lit 57203, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.11.0.p0001,1,0,e:kQ6SER.B.11.0.p00011,3]]") (LocatedTree.node (lo := nat_lit 57204) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 57204) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock572 (.ordinary (.before ⟨nat_lit 57303, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "e,e:kQ6SER.B.12.0.p0,0,0,e:kQ6SER.B.12.0.p00,12]]") labelsDescBlock573) (.ordinary (.before ⟨nat_lit 57403, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.12.0.p0000,0,0,e:kQ6SER.B.12.0.p00000,5]]") (LocatedTree.node (lo := nat_lit 57404) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock574 (.ordinary (.before ⟨nat_lit 57503, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.12.0.p0001,1,0,e:kQ6SER.B.12.0.p00011,1]]") labelsDescBlock575)))))) (.ordinary (.before ⟨nat_lit 57603,
    Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.13.0.p0,0,0,e:kQ6SER.B.13.0.p00,10]]") (LocatedTree.node (lo := nat_lit 57604) (nl := nat_lit 3199) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 57604) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 57604) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 57604) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 57604) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 57604) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock576 (.ordinary (.before ⟨nat_lit 57703, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.13.0.p0000,0,0,e:kQ6SER.B.13.0.p00000,3]]") labelsDescBlock577) (.ordinary (.before ⟨nat_lit 57803, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.13.0.p0001,1,0,e:kQ6SER.B.13.0.p00011,12]]") (LocatedTree.node (lo := nat_lit 57804) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock578 (.ordinary (.before
    ⟨nat_lit 57903, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.14.0.p,1,1,e:kQ6SER.BAD,9]]") labelsDescBlock579)) (.ordinary (.before ⟨nat_lit 58003, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.14.0.p0000,0,0,e:kQ6SER.B.14.0.p00000,1]]") (LocatedTree.node (lo := nat_lit 58004) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 58004) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock580 (.ordinary (.before ⟨nat_lit 58103, Nat.le_of_ble_eq_true rfl⟩)
    .northNp "e,e:kQ6SER.B.14.0.p0001,1,0,e:kQ6SER.B.14.0.p00011,10]]") labelsDescBlock581) (.ordinary (.before ⟨nat_lit 58203, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.15.0.p,1,1,e:kQ6SER.BAD,7]]") (LocatedTree.node (lo := nat_lit 58204) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock582 (.ordinary (.before ⟨nat_lit 58303, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.15.0.p0000,0,0,e:kQ6SER.B.15.0.p00000,16]]") labelsDescBlock583))) (.ordinary (.before ⟨nat_lit 58403,
    Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.15.0.p0001,0,0,e:kQ6SER.B.15.0.p00010,9]]") (LocatedTree.node (lo := nat_lit 58404) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 58404) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 58404) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock584 (.ordinary (.before ⟨nat_lit 58503, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.2.0.p0,1,1,e:kQ6SER.BAD,7]]") labelsDescBlock585) (.ordinary
    (.before ⟨nat_lit 58603, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.2.0.p00000,0,0,e:kQ6SER.A.2.0.p,16]]") (LocatedTree.node (lo := nat_lit 58604) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock586 (.ordinary (.before ⟨nat_lit 58703, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.2.0.p00010,0,0,e:kQ6SER.B.3.0.p,7]]") labelsDescBlock587)) (.ordinary (.before ⟨nat_lit 58803, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.3.0.p0,1,1,e:kQ6SER.BAD,5]]") (LocatedTree.node (lo
    := nat_lit 58804) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 58804) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock588 (.ordinary (.before ⟨nat_lit 58903, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.3.0.p00000,0,0,e:kQ6SER.A.3.0.p,14]]") labelsDescBlock589) (.ordinary (.before ⟨nat_lit 59003, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.3.0.p00010,0,0,e:kQ6SER.B.4.0.p,5]]") (LocatedTree.node (lo := nat_lit 59004) (nl := nat_lit 99) (nr := nat_lit
    99) labelsDescBlock590 (.ordinary (.before ⟨nat_lit 59103, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.4.0.p0,1,1,e:kQ6SER.BAD,3]]") labelsDescBlock591)))) (.ordinary (.before ⟨nat_lit 59203, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.4.0.p00000,0,0,e:kQ6SER.A.4.0.p,12]]") (LocatedTree.node (lo := nat_lit 59204) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 59204) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 59204) (nl :=
    nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 59204) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock592 (.ordinary (.before ⟨nat_lit 59303, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.4.0.p00010,0,0,e:kQ6SER.B.5.0.p,3]]") labelsDescBlock593) (.ordinary (.before ⟨nat_lit 59403, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.5.0.p0,1,1,e:kQ6SER.BAD,1]]") (LocatedTree.node (lo := nat_lit 59404) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock594 (.ordinary
    (.before ⟨nat_lit 59503, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.5.0.p00000,0,0,e:kQ6SER.A.5.0.p,10]]") labelsDescBlock595)) (.ordinary (.before ⟨nat_lit 59603, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.5.0.p00010,0,0,e:kQ6SER.B.6.0.p,1]]") (LocatedTree.node (lo := nat_lit 59604) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 59604) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock596 (.ordinary (.before ⟨nat_lit 59703, Nat.le_of_ble_eq_true
    rfl⟩) .northNp "e,e:kQ6SER.B.6.0.p0,1,1,e:kQ6SER.BAD,10]]") labelsDescBlock597) (.ordinary (.before ⟨nat_lit 59803, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.6.0.p0000,1,1,e:kQ6SER.B.6.0.p00001,9]]") (LocatedTree.node (lo := nat_lit 59804) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock598 (.ordinary (.before ⟨nat_lit 59903, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.6.0.p00010,0,0,e:kQ6SER.B.7.0.p,16]]") labelsDescBlock599))) (.ordinary (.before ⟨nat_lit 60003,
    Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.7.0.p0,0,0,e:kQ6SER.B.7.0.p00,9]]") (LocatedTree.node (lo := nat_lit 60004) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 60004) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 60004) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock600 (.ordinary (.before ⟨nat_lit 60103, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.7.0.p0000,1,1,e:kQ6SER.B.7.0.p00001,7]]") labelsDescBlock601)
    (.ordinary (.before ⟨nat_lit 60203, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.7.0.p00010,0,0,e:kQ6SER.B.8.0.p,14]]") (LocatedTree.node (lo := nat_lit 60204) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock602 (.ordinary (.before ⟨nat_lit 60303, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.8.0.p0,0,0,e:kQ6SER.B.8.0.p00,7]]") labelsDescBlock603)) (.ordinary (.before ⟨nat_lit 60403, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.8.0.p0000,1,1,e:kQ6SER.B.8.0.p00001,5]]")
    (LocatedTree.node (lo := nat_lit 60404) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 60404) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock604 (.ordinary (.before ⟨nat_lit 60503, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.8.0.p00010,0,0,e:kQ6SER.B.9.0.p,12]]") labelsDescBlock605) (.ordinary (.before ⟨nat_lit 60603, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.9.0.p0,0,0,e:kQ6SER.B.9.0.p00,5]]") (LocatedTree.node (lo := nat_lit 60604) (nl := nat_lit
    99) (nr := nat_lit 99) labelsDescBlock606 (.ordinary (.before ⟨nat_lit 60703, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.9.0.p0000,1,1,e:kQ6SER.B.9.0.p00001,3]]") labelsDescBlock607))))) (.ordinary (.before ⟨nat_lit 60803, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.B.9.0.p00010,0,0,e:kQ6SER.B.10.0.p,10]]") (LocatedTree.node (lo := nat_lit 60804) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 60804) (nl := nat_lit 799) (nr := nat_lit 799)
    (LocatedTree.node (lo := nat_lit 60804) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 60804) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 60804) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock608 (.ordinary (.before ⟨nat_lit 60903, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p,0,0,e:kQ6SER.BODY.15.0.p0,3]]") labelsDescBlock609) (.ordinary (.before ⟨nat_lit 61003, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "e,e:kQ6SER.BODY.15.0.p001,1,1,e:kQ6SER.BODY.15.0.p0011,1]]") (LocatedTree.node (lo := nat_lit 61004) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock610 (.ordinary (.before ⟨nat_lit 61103, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p00111,1,0,e:kQ6SER.BODY.15.0.p,5]]") labelsDescBlock611)) (.ordinary (.before ⟨nat_lit 61203, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p01000,0,0,e:kQ6SER.BODY.15.0.p,14]]") (LocatedTree.node (lo := nat_lit 61204) (nl :=
    nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 61204) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock612 (.ordinary (.before ⟨nat_lit 61303, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p01010,0,0,e:kQ6SER.BODY.15.0.p,7]]") labelsDescBlock613) (.ordinary (.before ⟨nat_lit 61403, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p10,1,1,e:kQ6SER.BODY.15.0.p101,5]]") (LocatedTree.node (lo := nat_lit 61404) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock614 (.ordinary (.before ⟨nat_lit 61503, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p10001,0,0,e:kQ6SER.BODY.15.0.p,10]]") labelsDescBlock615))) (.ordinary (.before ⟨nat_lit 61603, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p10011,0,0,e:kQ6SER.BODY.15.0.p,1]]") (LocatedTree.node (lo := nat_lit 61604) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 61604) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit
    61604) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock616 (.ordinary (.before ⟨nat_lit 61703, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p10100,0,0,e:kQ6SER.BODY.15.0.p,7]]") labelsDescBlock617) (.ordinary (.before ⟨nat_lit 61803, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p10110,1,1,e:kQ6SER.BODY.15.0.p,3]]") (LocatedTree.node (lo := nat_lit 61804) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock618 (.ordinary (.before ⟨nat_lit 61903,
    Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p1100,0,0,e:kQ6SER.BODY.15.0.p11000,10]]") labelsDescBlock619)) (.ordinary (.before ⟨nat_lit 62003, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p1101,0,0,e:kQ6SER.BODY.15.0.p11010,1]]") (LocatedTree.node (lo := nat_lit 62004) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 62004) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock620 (.ordinary (.before ⟨nat_lit 62103, Nat.le_of_ble_eq_true
    rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p111,0,0,e:kQ6SER.BODY.15.0.p1110,9]]") labelsDescBlock621) (.ordinary (.before ⟨nat_lit 62203, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.BODY.15.0.p11101,1,1,e:kQ6SER.BODY.15.0.p,3]]") (LocatedTree.node (lo := nat_lit 62204) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock622 (.ordinary (.before ⟨nat_lit 62303, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.D0.0.0.p,0,0,e:kQ6SER.D0.0.0.p0,10]]") labelsDescBlock623)))) (.ordinary (.before
    ⟨nat_lit 62403, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.D0.0.0.p010,0,0,e:kQ6SER.BAD,3]]") (LocatedTree.node (lo := nat_lit 62404) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 62404) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 62404) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 62404) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock624 (.ordinary (.before ⟨nat_lit 62503, Nat.le_of_ble_eq_true rfl⟩)
    .northNp "e,e:kQ6SER.D0.0.0.p01011,1,1,e:kQ6SER.BAD,1]]") labelsDescBlock625) (.ordinary (.before ⟨nat_lit 62603, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.D1.0.0.p010,0,0,e:kQ6SER.BAD,10]]") (LocatedTree.node (lo := nat_lit 62604) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock626 (.ordinary (.before ⟨nat_lit 62703, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.D1.0.0.p01011,0,0,e:kQ6SER.MARK.0.0.p,3]]") labelsDescBlock627)) (.ordinary (.before ⟨nat_lit 62803,
    Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.MARK.0.0.p0,1,1,e:kQ6SER.BAD,1]]") (LocatedTree.node (lo := nat_lit 62804) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 62804) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock628 (.ordinary (.before ⟨nat_lit 62903, Nat.le_of_ble_eq_true rfl⟩) .northNp "e,e:kQ6SER.MARK.0.0.p0001,1,0,e:kQ6SER.MARK.0.0.p00011,9]]") labelsDescBlock629) (.ordinary (.before ⟨nat_lit 63003, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "o,o:kPROBE6.DONE.b0.seen1.p,0,0,o:kPROBE6.BAD,1]]") (LocatedTree.node (lo := nat_lit 63004) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock630 (.ordinary (.before ⟨nat_lit 63103, Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.E.b0.seen1.p0,1,1,o:kPROBE6.BAD,10]]") labelsDescBlock631))) (.ordinary (.before ⟨nat_lit 63203, Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.E.b0.seen1.p0010,1,1,o:kPROBE6.BAD,9]]") (LocatedTree.node (lo := nat_lit 63204) (nl := nat_lit 399) (nr := nat_lit
    399) (LocatedTree.node (lo := nat_lit 63204) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 63204) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock632 (.ordinary (.before ⟨nat_lit 63303, Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.E.b1.seen1.p00,0,0,o:kPROBE6.BAD,1]]") labelsDescBlock633) (.ordinary (.before ⟨nat_lit 63403, Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.E.b1.seen1.p00100,1,1,o:kPROBE6.BAD,10]]") (LocatedTree.node (lo := nat_lit 63404) (nl
    := nat_lit 99) (nr := nat_lit 99) labelsDescBlock634 (.ordinary (.before ⟨nat_lit 63503, Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.P.b0.seen1.p0,1,1,o:kPROBE6.BAD,9]]") labelsDescBlock635)) (.ordinary (.before ⟨nat_lit 63603, Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.P.b0.seen1.p00000,0,0,o:kPROBE6.P.b0.seen1.p,1]]") (LocatedTree.node (lo := nat_lit 63604) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 63604) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock636 (.ordinary (.before ⟨nat_lit 63703, Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.P.b0.seen1.p00010,1,1,o:kPROBE6.BAD,10]]") labelsDescBlock637) (.ordinary (.before ⟨nat_lit 63803, Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.P.b1.seen0.p00,1,1,o:kPROBE6.BAD,9]]") (LocatedTree.node (lo := nat_lit 63804) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock638 (.ordinary (.before ⟨nat_lit 63903, Nat.le_of_ble_eq_true rfl⟩) .northNp
    "o,o:kPROBE6.P.b1.seen0.p00001,0,0,o:kPROBE6.P.b0.seen1.p,1]]") labelsDescBlock639))))))) (.ordinary (.before ⟨nat_lit 64003, Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.P.b1.seen1.p00,1,1,o:kPROBE6.BAD,10]]") (LocatedTree.node (lo := nat_lit 64004) (nl := nat_lit 6400) (nr := nat_lit 6399) (LocatedTree.node (lo := nat_lit 64004) (nl := nat_lit 3200) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 64004) (nl := nat_lit 1600) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 64004)
    (nl := nat_lit 800) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 64004) (nl := nat_lit 400) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 64004) (nl := nat_lit 200) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 64004) (nl := nat_lit 100) (nr := nat_lit 99) labelsDescBlock640 (.ordinary (.before ⟨nat_lit 64104, Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.P.b1.seen1.p00001,0,0,o:kPROBE6.P.b0.seen1.p,0]]") labelsDescBlock641) (.ordinary (.before ⟨nat_lit 64204,
    Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.S.b1.seen0.p,0,0,o:kPROBE6.S.b1.seen0.p0,2]]") (LocatedTree.node (lo := nat_lit 64205) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock642 (.ordinary (.before ⟨nat_lit 64304, Nat.le_of_ble_eq_true rfl⟩) .northNp "o,o:kPROBE6.S.b1.seen0.p000,1,1,o:kPROBE6.S.b1.seen0.p0001,11]]") labelsDescBlock643)) (.ordinary (.before ⟨nat_lit 64404, Nat.le_of_ble_eq_true rfl⟩) .northOddRepair "o,o:kPROBE6.E.b0.seen1.p,0,0,o:kPROBE6.E.b0.seen1.p0,0]]")
    (LocatedTree.node (lo := nat_lit 64405) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 64405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock644 (.ordinary (.before ⟨nat_lit 64504, Nat.le_of_ble_eq_true rfl⟩) .northOddRepair "o,o:kPROBE6.E.b1.seen1.p0010,0,0,o:kPROBE6.E.b1.seen1.p00100,0]]") labelsDescBlock645) (.ordinary (.before ⟨nat_lit 64604, Nat.le_of_ble_eq_true rfl⟩) .northOddRepair "o,o:kPROBE6.P.b0.seen1.p0001,0,0,o:kPROBE6.P.b0.seen1.p00010,0]]")
    (LocatedTree.node (lo := nat_lit 64605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock646 (.ordinary (.before ⟨nat_lit 64704, Nat.le_of_ble_eq_true rfl⟩) .northOddRepair "o,o:kPROBE6.P.b1.seen1.p0,0,0,o:kPROBE6.P.b1.seen1.p00,0]]") labelsDescBlock647))) (.ordinary (.before ⟨nat_lit 64804, Nat.le_of_ble_eq_true rfl⟩) .northOddRepair "o,o:kPROBE6.S.b1.seen0.p00,0,0,o:kPROBE6.S.b1.seen0.p000,0]]") (LocatedTree.node (lo := nat_lit 64805) (nl := nat_lit 399) (nr := nat_lit 399)
    (LocatedTree.node (lo := nat_lit 64805) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 64805) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock648 (.ordinary (.before ⟨nat_lit 64904, Nat.le_of_ble_eq_true rfl⟩) .northQ "e,e:kPROBE6.P.b1.seen0.p00000,0]]") labelsDescBlock649) (.ordinary (.before ⟨nat_lit 65004, Nat.le_of_ble_eq_true rfl⟩) .northQ "e,e:kQ6SER.A.11.0.p00000,0]]") (LocatedTree.node (lo := nat_lit 65005) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock650 (.ordinary (.before ⟨nat_lit 65104, Nat.le_of_ble_eq_true rfl⟩) .northQ "e,e:kQ6SER.A.14.1.p00001,0]]") labelsDescBlock651)) (.ordinary (.before ⟨nat_lit 65204, Nat.le_of_ble_eq_true rfl⟩) .northQ "e,e:kQ6SER.A.4.1.p,0]]") (LocatedTree.node (lo := nat_lit 65205) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 65205) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock652 (.ordinary (.before ⟨nat_lit 65304, Nat.le_of_ble_eq_true rfl⟩) .northQ
    "e,e:kQ6SER.A.8.0.p0,0]]") labelsDescBlock653) (.ordinary (.before ⟨nat_lit 65404, Nat.le_of_ble_eq_true rfl⟩) .northQ "e,e:kQ6SER.B.11.0.p000,0]]") (LocatedTree.node (lo := nat_lit 65405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock654 (.ordinary (.before ⟨nat_lit 65504, Nat.le_of_ble_eq_true rfl⟩) .northQ "e,e:kQ6SER.B.2.0.p0000,0]]") labelsDescBlock655)))) (.ordinary (.before ⟨nat_lit 65604, Nat.le_of_ble_eq_true rfl⟩) .northQ "e,e:kQ6SER.B.7.0.p0000,0]]") (LocatedTree.node (lo
    := nat_lit 65605) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 65605) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 65605) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 65605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock656 (.ordinary (.before ⟨nat_lit 65704, Nat.le_of_ble_eq_true rfl⟩) .northQ "e,e:kQ6SER.BODY.15.0.p10011,0]]") labelsDescBlock657) (.ordinary (.before ⟨nat_lit 65804, Nat.le_of_ble_eq_true
    rfl⟩) .northQ "o,o:kPROBE6.E.b0.seen1.p00,0]]") (LocatedTree.node (lo := nat_lit 65805) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock658 (.ordinary (.before ⟨nat_lit 65904, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.BAD,0,0,e:kPROBE6.BAD,24]]") labelsDescBlock659)) (.ordinary (.before ⟨nat_lit 66004, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.DONE.b1.seen1.p,0,0,e:kPROBE6.BAD,24]]") (LocatedTree.node (lo := nat_lit 66005) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 66005) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock660 (.ordinary (.before ⟨nat_lit 66104, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.E.b0.seen1.p0,0,0,e:kPROBE6.E.b0.seen1.p00,24]]") labelsDescBlock661) (.ordinary (.before ⟨nat_lit 66204, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.E.b0.seen1.p001,0,0,e:kPROBE6.E.b0.seen1.p0010,24]]") (LocatedTree.node (lo := nat_lit 66205) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock662
    (.ordinary (.before ⟨nat_lit 66304, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.E.b0.seen1.p00100,0,0,e:kPROBE6.DONE.b0.seen1.p,24]]") labelsDescBlock663))) (.ordinary (.before ⟨nat_lit 66404, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.E.b1.seen1.p0,0,0,e:kPROBE6.E.b1.seen1.p00,24]]") (LocatedTree.node (lo := nat_lit 66405) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 66405) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit
    66405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock664 (.ordinary (.before ⟨nat_lit 66504, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.E.b1.seen1.p001,0,0,e:kPROBE6.E.b1.seen1.p0010,24]]") labelsDescBlock665) (.ordinary (.before ⟨nat_lit 66604, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.E.b1.seen1.p00100,0,0,e:kPROBE6.DONE.b1.seen1.p,24]]") (LocatedTree.node (lo := nat_lit 66605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock666 (.ordinary (.before ⟨nat_lit
    66704, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.P.b0.seen1.p,0,0,e:kPROBE6.P.b0.seen1.p0,24]]") labelsDescBlock667)) (.ordinary (.before ⟨nat_lit 66804, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.P.b0.seen1.p00,0,0,e:kPROBE6.P.b0.seen1.p000,24]]") (LocatedTree.node (lo := nat_lit 66805) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 66805) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock668 (.ordinary (.before ⟨nat_lit 66904,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.P.b0.seen1.p0000,0,0,e:kPROBE6.P.b0.seen1.p00000,24]]") labelsDescBlock669) (.ordinary (.before ⟨nat_lit 67004, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.P.b0.seen1.p00001,0,0,e:kPROBE6.P.b0.seen1.p,24]]") (LocatedTree.node (lo := nat_lit 67005) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock670 (.ordinary (.before ⟨nat_lit 67104, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kPROBE6.P.b0.seen1.p00010,0,0,e:kPROBE6.E.b0.seen1.p,24]]") labelsDescBlock671))))) (.ordinary (.before ⟨nat_lit 67204, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.P.b1.seen0.p0,0,0,e:kPROBE6.P.b1.seen0.p00,24]]") (LocatedTree.node (lo := nat_lit 67205) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 67205) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 67205) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit
    67205) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 67205) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock672 (.ordinary (.before ⟨nat_lit 67304, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.P.b1.seen0.p000,0,0,e:kPROBE6.P.b1.seen0.p0000,24]]") labelsDescBlock673) (.ordinary (.before ⟨nat_lit 67404, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.P.b1.seen0.p00000,0,0,e:kPROBE6.P.b1.seen1.p,24]]") (LocatedTree.node (lo := nat_lit 67405) (nl :=
    nat_lit 99) (nr := nat_lit 99) labelsDescBlock674 (.ordinary (.before ⟨nat_lit 67504, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.P.b1.seen1.p,0,0,e:kPROBE6.P.b1.seen1.p0,24]]") labelsDescBlock675)) (.ordinary (.before ⟨nat_lit 67604, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.P.b1.seen1.p00,0,0,e:kPROBE6.P.b1.seen1.p000,24]]") (LocatedTree.node (lo := nat_lit 67605) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 67605) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock676 (.ordinary (.before ⟨nat_lit 67704, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.P.b1.seen1.p0000,0,1,e:kPROBE6.P.b1.seen1.p00000,24]]") labelsDescBlock677) (.ordinary (.before ⟨nat_lit 67804, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.P.b1.seen1.p00001,0,0,e:kPROBE6.P.b0.seen1.p,24]]") (LocatedTree.node (lo := nat_lit 67805) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock678 (.ordinary (.before ⟨nat_lit 67904, Nat.le_of_ble_eq_true
    rfl⟩) .northReturn "e,e:kPROBE6.P.b1.seen1.p00010,0,0,e:kPROBE6.E.b1.seen1.p,24]]") labelsDescBlock679))) (.ordinary (.before ⟨nat_lit 68004, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.S.b1.seen0.p0,0,0,e:kPROBE6.S.b1.seen0.p00,24]]") (LocatedTree.node (lo := nat_lit 68005) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 68005) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 68005) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock680
    (.ordinary (.before ⟨nat_lit 68104, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.S.b1.seen0.p000,0,0,e:kPROBE6.BAD,24]]") labelsDescBlock681) (.ordinary (.before ⟨nat_lit 68204, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kPROBE6.S.b1.seen0.p00010,0,0,e:kPROBE6.P.b1.seen0.p,24]]") (LocatedTree.node (lo := nat_lit 68205) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock682 (.ordinary (.before ⟨nat_lit 68304, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.1.0.p0,0,0,e:kQ6SER.A.1.0.p00,24]]") labelsDescBlock683)) (.ordinary (.before ⟨nat_lit 68404, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.1.0.p000,0,0,e:kQ6SER.A.1.0.p0000,24]]") (LocatedTree.node (lo := nat_lit 68405) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 68405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock684 (.ordinary (.before ⟨nat_lit 68504, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.1.0.p00000,0,0,e:kQ6SER.B.1.0.p,3]]") labelsDescBlock685) (.ordinary (.before ⟨nat_lit 68604, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.1.1.p,0,0,e:kQ6SER.A.1.1.p0,3]]") (LocatedTree.node (lo := nat_lit 68605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock686 (.ordinary (.before ⟨nat_lit 68704, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.1.1.p00,0,0,e:kQ6SER.A.1.1.p000,3]]") labelsDescBlock687)))) (.ordinary (.before ⟨nat_lit 68804,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.1.1.p0000,0,1,e:kQ6SER.A.1.1.p00000,26]]") (LocatedTree.node (lo := nat_lit 68805) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 68805) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 68805) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 68805) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock688 (.ordinary (.before ⟨nat_lit 68904, Nat.le_of_ble_eq_true rfl⟩)
    .northReturn "e,e:kQ6SER.A.1.1.p00001,0,0,e:kQ6SER.B.1.0.p,24]]") labelsDescBlock689) (.ordinary (.before ⟨nat_lit 69004, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.10.0.p0,0,0,e:kQ6SER.A.10.0.p00,24]]") (LocatedTree.node (lo := nat_lit 69005) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock690 (.ordinary (.before ⟨nat_lit 69104, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.10.0.p000,0,0,e:kQ6SER.A.10.0.p0000,24]]") labelsDescBlock691)) (.ordinary (.before ⟨nat_lit
    69204, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.10.0.p00000,0,0,e:kQ6SER.B.10.0.p,3]]") (LocatedTree.node (lo := nat_lit 69205) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 69205) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock692 (.ordinary (.before ⟨nat_lit 69304, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.10.1.p,0,0,e:kQ6SER.A.10.1.p0,3]]") labelsDescBlock693) (.ordinary (.before ⟨nat_lit 69404, Nat.le_of_ble_eq_true rfl⟩)
    .northReturn "e,e:kQ6SER.A.10.1.p00,0,0,e:kQ6SER.A.10.1.p000,3]]") (LocatedTree.node (lo := nat_lit 69405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock694 (.ordinary (.before ⟨nat_lit 69504, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.10.1.p0000,0,1,e:kQ6SER.A.10.1.p00000,26]]") labelsDescBlock695))) (.ordinary (.before ⟨nat_lit 69604, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.10.1.p00001,0,0,e:kQ6SER.B.10.0.p,24]]") (LocatedTree.node (lo := nat_lit 69605) (nl :=
    nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 69605) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 69605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock696 (.ordinary (.before ⟨nat_lit 69704, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.11.0.p0,0,0,e:kQ6SER.A.11.0.p00,24]]") labelsDescBlock697) (.ordinary (.before ⟨nat_lit 69804, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.11.0.p000,0,0,e:kQ6SER.A.11.0.p0000,24]]")
    (LocatedTree.node (lo := nat_lit 69805) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock698 (.ordinary (.before ⟨nat_lit 69904, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.11.0.p00000,0,0,e:kQ6SER.B.11.0.p,3]]") labelsDescBlock699)) (.ordinary (.before ⟨nat_lit 70004, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.11.1.p,0,0,e:kQ6SER.A.11.1.p0,3]]") (LocatedTree.node (lo := nat_lit 70005) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 70005) (nl
    := nat_lit 99) (nr := nat_lit 99) labelsDescBlock700 (.ordinary (.before ⟨nat_lit 70104, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.11.1.p00,0,0,e:kQ6SER.A.11.1.p000,3]]") labelsDescBlock701) (.ordinary (.before ⟨nat_lit 70204, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.11.1.p0000,0,1,e:kQ6SER.A.11.1.p00000,26]]") (LocatedTree.node (lo := nat_lit 70205) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock702 (.ordinary (.before ⟨nat_lit 70304, Nat.le_of_ble_eq_true
    rfl⟩) .northReturn "e,e:kQ6SER.A.11.1.p00001,0,0,e:kQ6SER.B.11.0.p,24]]") labelsDescBlock703)))))) (.ordinary (.before ⟨nat_lit 70404, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.12.0.p0,0,0,e:kQ6SER.A.12.0.p00,24]]") (LocatedTree.node (lo := nat_lit 70405) (nl := nat_lit 3199) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 70405) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 70405) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo :=
    nat_lit 70405) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 70405) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 70405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock704 (.ordinary (.before ⟨nat_lit 70504, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.12.0.p000,0,0,e:kQ6SER.A.12.0.p0000,24]]") labelsDescBlock705) (.ordinary (.before ⟨nat_lit 70604, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.12.0.p00000,0,0,e:kQ6SER.B.12.0.p,3]]") (LocatedTree.node (lo := nat_lit 70605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock706 (.ordinary (.before ⟨nat_lit 70704, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.12.1.p,0,0,e:kQ6SER.A.12.1.p0,3]]") labelsDescBlock707)) (.ordinary (.before ⟨nat_lit 70804, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.12.1.p00,0,0,e:kQ6SER.A.12.1.p000,3]]") (LocatedTree.node (lo := nat_lit 70805) (nl := nat_lit 199) (nr :=
    nat_lit 199) (LocatedTree.node (lo := nat_lit 70805) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock708 (.ordinary (.before ⟨nat_lit 70904, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.12.1.p0000,0,1,e:kQ6SER.A.12.1.p00000,26]]") labelsDescBlock709) (.ordinary (.before ⟨nat_lit 71004, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.12.1.p00001,0,0,e:kQ6SER.B.12.0.p,24]]") (LocatedTree.node (lo := nat_lit 71005) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock710
    (.ordinary (.before ⟨nat_lit 71104, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.13.0.p0,0,0,e:kQ6SER.A.13.0.p00,24]]") labelsDescBlock711))) (.ordinary (.before ⟨nat_lit 71204, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.13.0.p000,0,0,e:kQ6SER.A.13.0.p0000,24]]") (LocatedTree.node (lo := nat_lit 71205) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 71205) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 71205) (nl := nat_lit
    99) (nr := nat_lit 99) labelsDescBlock712 (.ordinary (.before ⟨nat_lit 71304, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.13.0.p00000,0,0,e:kQ6SER.B.13.0.p,3]]") labelsDescBlock713) (.ordinary (.before ⟨nat_lit 71404, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.13.1.p,0,0,e:kQ6SER.A.13.1.p0,3]]") (LocatedTree.node (lo := nat_lit 71405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock714 (.ordinary (.before ⟨nat_lit 71504, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.13.1.p00,0,0,e:kQ6SER.A.13.1.p000,3]]") labelsDescBlock715)) (.ordinary (.before ⟨nat_lit 71604, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.13.1.p0000,0,1,e:kQ6SER.A.13.1.p00000,26]]") (LocatedTree.node (lo := nat_lit 71605) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 71605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock716 (.ordinary (.before ⟨nat_lit 71704, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.13.1.p00001,0,0,e:kQ6SER.B.13.0.p,24]]") labelsDescBlock717) (.ordinary (.before ⟨nat_lit 71804, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.14.0.p0,0,0,e:kQ6SER.A.14.0.p00,24]]") (LocatedTree.node (lo := nat_lit 71805) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock718 (.ordinary (.before ⟨nat_lit 71904, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.14.0.p000,0,0,e:kQ6SER.A.14.0.p0000,24]]") labelsDescBlock719)))) (.ordinary (.before ⟨nat_lit 72004,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.14.0.p00000,0,0,e:kQ6SER.B.14.0.p,3]]") (LocatedTree.node (lo := nat_lit 72005) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 72005) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 72005) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 72005) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock720 (.ordinary (.before ⟨nat_lit 72104, Nat.le_of_ble_eq_true rfl⟩)
    .northReturn "e,e:kQ6SER.A.14.1.p,0,0,e:kQ6SER.A.14.1.p0,3]]") labelsDescBlock721) (.ordinary (.before ⟨nat_lit 72204, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.14.1.p00,0,0,e:kQ6SER.A.14.1.p000,3]]") (LocatedTree.node (lo := nat_lit 72205) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock722 (.ordinary (.before ⟨nat_lit 72304, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.14.1.p0000,0,1,e:kQ6SER.A.14.1.p00000,26]]") labelsDescBlock723)) (.ordinary (.before ⟨nat_lit
    72404, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.14.1.p00001,0,0,e:kQ6SER.B.14.0.p,24]]") (LocatedTree.node (lo := nat_lit 72405) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 72405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock724 (.ordinary (.before ⟨nat_lit 72504, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.15.0.p0,0,0,e:kQ6SER.A.15.0.p00,24]]") labelsDescBlock725) (.ordinary (.before ⟨nat_lit 72604, Nat.le_of_ble_eq_true rfl⟩)
    .northReturn "e,e:kQ6SER.A.15.0.p000,0,0,e:kQ6SER.A.15.0.p0000,24]]") (LocatedTree.node (lo := nat_lit 72605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock726 (.ordinary (.before ⟨nat_lit 72704, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.15.0.p00000,0,0,e:kQ6SER.B.15.0.p,3]]") labelsDescBlock727))) (.ordinary (.before ⟨nat_lit 72804, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.15.1.p,0,0,e:kQ6SER.A.15.1.p0,3]]") (LocatedTree.node (lo := nat_lit 72805) (nl :=
    nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 72805) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 72805) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock728 (.ordinary (.before ⟨nat_lit 72904, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.15.1.p00,0,0,e:kQ6SER.A.15.1.p000,3]]") labelsDescBlock729) (.ordinary (.before ⟨nat_lit 73004, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.15.1.p0000,0,1,e:kQ6SER.A.15.1.p00000,26]]")
    (LocatedTree.node (lo := nat_lit 73005) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock730 (.ordinary (.before ⟨nat_lit 73104, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.15.1.p00001,0,0,e:kQ6SER.B.15.0.p,24]]") labelsDescBlock731)) (.ordinary (.before ⟨nat_lit 73204, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.2.0.p0,0,0,e:kQ6SER.A.2.0.p00,24]]") (LocatedTree.node (lo := nat_lit 73205) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 73205)
    (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock732 (.ordinary (.before ⟨nat_lit 73304, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.2.0.p000,0,0,e:kQ6SER.A.2.0.p0000,24]]") labelsDescBlock733) (.ordinary (.before ⟨nat_lit 73404, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.2.0.p00000,0,0,e:kQ6SER.B.2.0.p,3]]") (LocatedTree.node (lo := nat_lit 73405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock734 (.ordinary (.before ⟨nat_lit 73504, Nat.le_of_ble_eq_true
    rfl⟩) .northReturn "e,e:kQ6SER.A.2.1.p,0,0,e:kQ6SER.A.2.1.p0,3]]") labelsDescBlock735))))) (.ordinary (.before ⟨nat_lit 73604, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.2.1.p00,0,0,e:kQ6SER.A.2.1.p000,3]]") (LocatedTree.node (lo := nat_lit 73605) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 73605) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 73605) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 73605)
    (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 73605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock736 (.ordinary (.before ⟨nat_lit 73704, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.2.1.p0000,0,1,e:kQ6SER.A.2.1.p00000,26]]") labelsDescBlock737) (.ordinary (.before ⟨nat_lit 73804, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.2.1.p00001,0,0,e:kQ6SER.B.2.0.p,24]]") (LocatedTree.node (lo := nat_lit 73805) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock738 (.ordinary (.before ⟨nat_lit 73904, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.3.0.p0,0,0,e:kQ6SER.A.3.0.p00,24]]") labelsDescBlock739)) (.ordinary (.before ⟨nat_lit 74004, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.3.0.p000,0,0,e:kQ6SER.A.3.0.p0000,24]]") (LocatedTree.node (lo := nat_lit 74005) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 74005) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock740 (.ordinary (.before
    ⟨nat_lit 74104, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.3.0.p00000,0,0,e:kQ6SER.B.3.0.p,3]]") labelsDescBlock741) (.ordinary (.before ⟨nat_lit 74204, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.3.1.p,0,0,e:kQ6SER.A.3.1.p0,3]]") (LocatedTree.node (lo := nat_lit 74205) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock742 (.ordinary (.before ⟨nat_lit 74304, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.3.1.p00,0,0,e:kQ6SER.A.3.1.p000,3]]")
    labelsDescBlock743))) (.ordinary (.before ⟨nat_lit 74404, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.3.1.p0000,0,1,e:kQ6SER.A.3.1.p00000,26]]") (LocatedTree.node (lo := nat_lit 74405) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 74405) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 74405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock744 (.ordinary (.before ⟨nat_lit 74504, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.3.1.p00001,0,0,e:kQ6SER.B.3.0.p,24]]") labelsDescBlock745) (.ordinary (.before ⟨nat_lit 74604, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.4.0.p0,0,0,e:kQ6SER.A.4.0.p00,24]]") (LocatedTree.node (lo := nat_lit 74605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock746 (.ordinary (.before ⟨nat_lit 74704, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.4.0.p000,0,0,e:kQ6SER.A.4.0.p0000,24]]") labelsDescBlock747)) (.ordinary (.before ⟨nat_lit 74804,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.4.0.p00000,0,0,e:kQ6SER.B.4.0.p,3]]") (LocatedTree.node (lo := nat_lit 74805) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 74805) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock748 (.ordinary (.before ⟨nat_lit 74904, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.4.1.p,0,0,e:kQ6SER.A.4.1.p0,3]]") labelsDescBlock749) (.ordinary (.before ⟨nat_lit 75004, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.4.1.p00,0,0,e:kQ6SER.A.4.1.p000,3]]") (LocatedTree.node (lo := nat_lit 75005) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock750 (.ordinary (.before ⟨nat_lit 75104, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.4.1.p0000,0,1,e:kQ6SER.A.4.1.p00000,26]]") labelsDescBlock751)))) (.ordinary (.before ⟨nat_lit 75204, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.4.1.p00001,0,0,e:kQ6SER.B.4.0.p,24]]") (LocatedTree.node (lo := nat_lit 75205) (nl := nat_lit 799) (nr
    := nat_lit 799) (LocatedTree.node (lo := nat_lit 75205) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 75205) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 75205) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock752 (.ordinary (.before ⟨nat_lit 75304, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.5.0.p0,0,0,e:kQ6SER.A.5.0.p00,24]]") labelsDescBlock753) (.ordinary (.before ⟨nat_lit 75404, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.5.0.p000,0,0,e:kQ6SER.A.5.0.p0000,24]]") (LocatedTree.node (lo := nat_lit 75405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock754 (.ordinary (.before ⟨nat_lit 75504, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.5.0.p00000,0,0,e:kQ6SER.B.5.0.p,3]]") labelsDescBlock755)) (.ordinary (.before ⟨nat_lit 75604, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.5.1.p,0,0,e:kQ6SER.A.5.1.p0,3]]") (LocatedTree.node (lo := nat_lit 75605) (nl := nat_lit 199) (nr :=
    nat_lit 199) (LocatedTree.node (lo := nat_lit 75605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock756 (.ordinary (.before ⟨nat_lit 75704, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.5.1.p00,0,0,e:kQ6SER.A.5.1.p000,3]]") labelsDescBlock757) (.ordinary (.before ⟨nat_lit 75804, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.5.1.p0000,0,1,e:kQ6SER.A.5.1.p00000,26]]") (LocatedTree.node (lo := nat_lit 75805) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock758 (.ordinary
    (.before ⟨nat_lit 75904, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.5.1.p00001,0,0,e:kQ6SER.B.5.0.p,24]]") labelsDescBlock759))) (.ordinary (.before ⟨nat_lit 76004, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.6.0.p0,0,0,e:kQ6SER.A.6.0.p00,24]]") (LocatedTree.node (lo := nat_lit 76005) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 76005) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 76005) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock760 (.ordinary (.before ⟨nat_lit 76104, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.6.0.p000,0,0,e:kQ6SER.A.6.0.p0000,24]]") labelsDescBlock761) (.ordinary (.before ⟨nat_lit 76204, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.6.0.p00000,0,0,e:kQ6SER.B.6.0.p,3]]") (LocatedTree.node (lo := nat_lit 76205) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock762 (.ordinary (.before ⟨nat_lit 76304, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.6.1.p,0,0,e:kQ6SER.A.6.1.p0,3]]") labelsDescBlock763)) (.ordinary (.before ⟨nat_lit 76404, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.6.1.p00,0,0,e:kQ6SER.A.6.1.p000,3]]") (LocatedTree.node (lo := nat_lit 76405) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 76405) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock764 (.ordinary (.before ⟨nat_lit 76504, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.6.1.p0000,0,1,e:kQ6SER.A.6.1.p00000,26]]") labelsDescBlock765) (.ordinary (.before ⟨nat_lit 76604, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.6.1.p00001,0,0,e:kQ6SER.B.6.0.p,24]]") (LocatedTree.node (lo := nat_lit 76605) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock766 (.ordinary (.before ⟨nat_lit 76704, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.7.0.p0,0,0,e:kQ6SER.A.7.0.p00,24]]") labelsDescBlock767)))))))) (.ordinary (.before ⟨nat_lit 76804,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.7.0.p000,0,0,e:kQ6SER.A.7.0.p0000,24]]") (LocatedTree.node (lo := nat_lit 76805) (nl := nat_lit 12800) (nr := nat_lit 12799) (LocatedTree.node (lo := nat_lit 76805) (nl := nat_lit 6400) (nr := nat_lit 6399) (LocatedTree.node (lo := nat_lit 76805) (nl := nat_lit 3200) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 76805) (nl := nat_lit 1600) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 76805) (nl := nat_lit 800) (nr := nat_lit 799)
    (LocatedTree.node (lo := nat_lit 76805) (nl := nat_lit 400) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 76805) (nl := nat_lit 200) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 76805) (nl := nat_lit 100) (nr := nat_lit 99) labelsDescBlock768 (.ordinary (.before ⟨nat_lit 76905, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.7.0.p00000,0,0,e:kQ6SER.B.7.0.p,5]]") labelsDescBlock769) (.ordinary (.before ⟨nat_lit 77005, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.7.1.p,0,0,e:kQ6SER.A.7.1.p0,5]]") (LocatedTree.node (lo := nat_lit 77006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock770 (.ordinary (.before ⟨nat_lit 77105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.7.1.p00,0,0,e:kQ6SER.A.7.1.p000,5]]") labelsDescBlock771)) (.ordinary (.before ⟨nat_lit 77205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.7.1.p0000,0,1,e:kQ6SER.A.7.1.p00000,2]]") (LocatedTree.node (lo := nat_lit 77206) (nl := nat_lit 199) (nr :=
    nat_lit 199) (LocatedTree.node (lo := nat_lit 77206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock772 (.ordinary (.before ⟨nat_lit 77305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.7.1.p00001,0,0,e:kQ6SER.B.7.0.p,2]]") labelsDescBlock773) (.ordinary (.before ⟨nat_lit 77405, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.8.0.p0,0,0,e:kQ6SER.A.8.0.p00,2]]") (LocatedTree.node (lo := nat_lit 77406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock774 (.ordinary
    (.before ⟨nat_lit 77505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.8.0.p000,0,0,e:kQ6SER.A.8.0.p0000,2]]") labelsDescBlock775))) (.ordinary (.before ⟨nat_lit 77605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.8.0.p00000,0,0,e:kQ6SER.B.8.0.p,5]]") (LocatedTree.node (lo := nat_lit 77606) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 77606) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 77606) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock776 (.ordinary (.before ⟨nat_lit 77705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.8.1.p,0,0,e:kQ6SER.A.8.1.p0,5]]") labelsDescBlock777) (.ordinary (.before ⟨nat_lit 77805, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.8.1.p00,0,0,e:kQ6SER.A.8.1.p000,5]]") (LocatedTree.node (lo := nat_lit 77806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock778 (.ordinary (.before ⟨nat_lit 77905, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.8.1.p0000,0,1,e:kQ6SER.A.8.1.p00000,2]]") labelsDescBlock779)) (.ordinary (.before ⟨nat_lit 78005, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.8.1.p00001,0,0,e:kQ6SER.B.8.0.p,2]]") (LocatedTree.node (lo := nat_lit 78006) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 78006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock780 (.ordinary (.before ⟨nat_lit 78105, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.9.0.p0,0,0,e:kQ6SER.A.9.0.p00,2]]") labelsDescBlock781) (.ordinary (.before ⟨nat_lit 78205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.9.0.p000,0,0,e:kQ6SER.A.9.0.p0000,2]]") (LocatedTree.node (lo := nat_lit 78206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock782 (.ordinary (.before ⟨nat_lit 78305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.9.0.p00000,0,0,e:kQ6SER.B.9.0.p,5]]") labelsDescBlock783)))) (.ordinary (.before ⟨nat_lit 78405,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.9.1.p,0,0,e:kQ6SER.A.9.1.p0,5]]") (LocatedTree.node (lo := nat_lit 78406) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 78406) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 78406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 78406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock784 (.ordinary (.before ⟨nat_lit 78505, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.A.9.1.p00,0,0,e:kQ6SER.A.9.1.p000,5]]") labelsDescBlock785) (.ordinary (.before ⟨nat_lit 78605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.9.1.p0000,0,1,e:kQ6SER.A.9.1.p00000,2]]") (LocatedTree.node (lo := nat_lit 78606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock786 (.ordinary (.before ⟨nat_lit 78705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.A.9.1.p00001,0,0,e:kQ6SER.B.9.0.p,2]]") labelsDescBlock787)) (.ordinary (.before ⟨nat_lit 78805,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.1.0.p0,0,0,e:kQ6SER.B.1.0.p00,2]]") (LocatedTree.node (lo := nat_lit 78806) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 78806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock788 (.ordinary (.before ⟨nat_lit 78905, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.1.0.p000,0,0,e:kQ6SER.B.1.0.p0000,2]]") labelsDescBlock789) (.ordinary (.before ⟨nat_lit 79005, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.B.1.0.p00000,0,0,e:kQ6SER.A.1.0.p,2]]") (LocatedTree.node (lo := nat_lit 79006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock790 (.ordinary (.before ⟨nat_lit 79105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.1.0.p0001,0,0,e:kQ6SER.B.1.0.p00010,2]]") labelsDescBlock791))) (.ordinary (.before ⟨nat_lit 79205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.1.0.p00011,0,0,e:kQ6SER.B.2.0.p,5]]") (LocatedTree.node (lo := nat_lit 79206) (nl := nat_lit 399) (nr :=
    nat_lit 399) (LocatedTree.node (lo := nat_lit 79206) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 79206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock792 (.ordinary (.before ⟨nat_lit 79305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.10.0.p0,0,0,e:kQ6SER.B.10.0.p00,5]]") labelsDescBlock793) (.ordinary (.before ⟨nat_lit 79405, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.10.0.p000,0,0,e:kQ6SER.B.10.0.p0000,5]]") (LocatedTree.node (lo :=
    nat_lit 79406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock794 (.ordinary (.before ⟨nat_lit 79505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.10.0.p00000,0,0,e:kQ6SER.A.10.0.p,5]]") labelsDescBlock795)) (.ordinary (.before ⟨nat_lit 79605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.10.0.p0001,0,0,e:kQ6SER.B.10.0.p00010,5]]") (LocatedTree.node (lo := nat_lit 79606) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 79606) (nl := nat_lit 99)
    (nr := nat_lit 99) labelsDescBlock796 (.ordinary (.before ⟨nat_lit 79705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.10.0.p00011,0,0,e:kQ6SER.B.11.0.p,7]]") labelsDescBlock797) (.ordinary (.before ⟨nat_lit 79805, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.11.0.p0,0,0,e:kQ6SER.B.11.0.p00,7]]") (LocatedTree.node (lo := nat_lit 79806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock798 (.ordinary (.before ⟨nat_lit 79905, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.B.11.0.p000,0,0,e:kQ6SER.B.11.0.p0000,7]]") labelsDescBlock799))))) (.ordinary (.before ⟨nat_lit 80005, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.11.0.p00000,0,0,e:kQ6SER.A.11.0.p,7]]") (LocatedTree.node (lo := nat_lit 80006) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 80006) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 80006) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 80006) (nl :=
    nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 80006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock800 (.ordinary (.before ⟨nat_lit 80105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.11.0.p0001,0,0,e:kQ6SER.B.11.0.p00010,7]]") labelsDescBlock801) (.ordinary (.before ⟨nat_lit 80205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.11.0.p00011,0,0,e:kQ6SER.B.12.0.p,9]]") (LocatedTree.node (lo := nat_lit 80206) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock802 (.ordinary (.before ⟨nat_lit 80305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.12.0.p0,0,0,e:kQ6SER.B.12.0.p00,9]]") labelsDescBlock803)) (.ordinary (.before ⟨nat_lit 80405, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.12.0.p000,0,0,e:kQ6SER.B.12.0.p0000,9]]") (LocatedTree.node (lo := nat_lit 80406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 80406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock804 (.ordinary (.before
    ⟨nat_lit 80505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.12.0.p00000,0,0,e:kQ6SER.A.12.0.p,9]]") labelsDescBlock805) (.ordinary (.before ⟨nat_lit 80605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.12.0.p0001,0,0,e:kQ6SER.B.12.0.p00010,9]]") (LocatedTree.node (lo := nat_lit 80606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock806 (.ordinary (.before ⟨nat_lit 80705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.12.0.p00011,1,1,e:kQ6SER.BAD,10]]")
    labelsDescBlock807))) (.ordinary (.before ⟨nat_lit 80805, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.13.0.p0,1,1,e:kQ6SER.BAD,10]]") (LocatedTree.node (lo := nat_lit 80806) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 80806) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 80806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock808 (.ordinary (.before ⟨nat_lit 80905, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.B.13.0.p000,1,1,e:kQ6SER.B.13.0.p0001,10]]") labelsDescBlock809) (.ordinary (.before ⟨nat_lit 81005, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.13.0.p00000,1,1,e:kQ6SER.BAD,10]]") (LocatedTree.node (lo := nat_lit 81006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock810 (.ordinary (.before ⟨nat_lit 81105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.13.0.p0001,1,0,e:kQ6SER.B.13.0.p00011,10]]") labelsDescBlock811)) (.ordinary (.before ⟨nat_lit 81205,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.13.0.p00011,1,1,e:kQ6SER.BAD,12]]") (LocatedTree.node (lo := nat_lit 81206) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 81206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock812 (.ordinary (.before ⟨nat_lit 81305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.14.0.p0,1,1,e:kQ6SER.BAD,12]]") labelsDescBlock813) (.ordinary (.before ⟨nat_lit 81405, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.B.14.0.p000,1,1,e:kQ6SER.B.14.0.p0001,12]]") (LocatedTree.node (lo := nat_lit 81406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock814 (.ordinary (.before ⟨nat_lit 81505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.14.0.p00000,1,1,e:kQ6SER.BAD,12]]") labelsDescBlock815)))) (.ordinary (.before ⟨nat_lit 81605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.14.0.p0001,1,0,e:kQ6SER.B.14.0.p00011,12]]") (LocatedTree.node (lo := nat_lit 81606) (nl := nat_lit 799)
    (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 81606) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 81606) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 81606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock816 (.ordinary (.before ⟨nat_lit 81705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.14.0.p00011,1,1,e:kQ6SER.BAD,14]]") labelsDescBlock817) (.ordinary (.before ⟨nat_lit 81805, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.B.15.0.p0,1,1,e:kQ6SER.BAD,14]]") (LocatedTree.node (lo := nat_lit 81806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock818 (.ordinary (.before ⟨nat_lit 81905, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.15.0.p000,1,1,e:kQ6SER.B.15.0.p0001,14]]") labelsDescBlock819)) (.ordinary (.before ⟨nat_lit 82005, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.15.0.p00000,1,1,e:kQ6SER.BAD,14]]") (LocatedTree.node (lo := nat_lit 82006) (nl := nat_lit 199) (nr := nat_lit
    199) (LocatedTree.node (lo := nat_lit 82006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock820 (.ordinary (.before ⟨nat_lit 82105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.15.0.p0001,1,1,e:kQ6SER.BAD,14]]") labelsDescBlock821) (.ordinary (.before ⟨nat_lit 82205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.2.0.p,1,1,e:kQ6SER.BAD,14]]") (LocatedTree.node (lo := nat_lit 82206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock822 (.ordinary (.before ⟨nat_lit
    82305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.2.0.p00,1,1,e:kQ6SER.BAD,14]]") labelsDescBlock823))) (.ordinary (.before ⟨nat_lit 82405, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.2.0.p0000,1,1,e:kQ6SER.B.2.0.p00001,14]]") (LocatedTree.node (lo := nat_lit 82406) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 82406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 82406) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock824 (.ordinary (.before ⟨nat_lit 82505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.2.0.p00001,1,1,e:kQ6SER.BAD,14]]") labelsDescBlock825) (.ordinary (.before ⟨nat_lit 82605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.2.0.p00010,1,1,e:kQ6SER.BAD,16]]") (LocatedTree.node (lo := nat_lit 82606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock826 (.ordinary (.before ⟨nat_lit 82705, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.B.3.0.p,1,1,e:kQ6SER.BAD,16]]") labelsDescBlock827)) (.ordinary (.before ⟨nat_lit 82805, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.3.0.p00,1,1,e:kQ6SER.BAD,16]]") (LocatedTree.node (lo := nat_lit 82806) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 82806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock828 (.ordinary (.before ⟨nat_lit 82905, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.3.0.p0000,1,1,e:kQ6SER.B.3.0.p00001,16]]")
    labelsDescBlock829) (.ordinary (.before ⟨nat_lit 83005, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.3.0.p00001,1,1,e:kQ6SER.BAD,16]]") (LocatedTree.node (lo := nat_lit 83006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock830 (.ordinary (.before ⟨nat_lit 83105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.3.0.p00010,1,1,e:kQ6SER.BAD,18]]") labelsDescBlock831)))))) (.ordinary (.before ⟨nat_lit 83205, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.B.4.0.p,1,1,e:kQ6SER.BAD,18]]") (LocatedTree.node (lo := nat_lit 83206) (nl := nat_lit 3199) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 83206) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 83206) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 83206) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 83206) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 83206) (nl := nat_lit 99)
    (nr := nat_lit 99) labelsDescBlock832 (.ordinary (.before ⟨nat_lit 83305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.4.0.p00,1,1,e:kQ6SER.BAD,18]]") labelsDescBlock833) (.ordinary (.before ⟨nat_lit 83405, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.4.0.p0000,1,1,e:kQ6SER.B.4.0.p00001,18]]") (LocatedTree.node (lo := nat_lit 83406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock834 (.ordinary (.before ⟨nat_lit 83505, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.B.4.0.p00001,1,1,e:kQ6SER.BAD,18]]") labelsDescBlock835)) (.ordinary (.before ⟨nat_lit 83605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.4.0.p00010,1,1,e:kQ6SER.BAD,1]]") (LocatedTree.node (lo := nat_lit 83606) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 83606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock836 (.ordinary (.before ⟨nat_lit 83705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.5.0.p,1,1,e:kQ6SER.BAD,1]]")
    labelsDescBlock837) (.ordinary (.before ⟨nat_lit 83805, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.5.0.p00,1,1,e:kQ6SER.BAD,1]]") (LocatedTree.node (lo := nat_lit 83806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock838 (.ordinary (.before ⟨nat_lit 83905, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.5.0.p0000,1,1,e:kQ6SER.B.5.0.p00001,1]]") labelsDescBlock839))) (.ordinary (.before ⟨nat_lit 84005, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.B.5.0.p00001,1,1,e:kQ6SER.BAD,1]]") (LocatedTree.node (lo := nat_lit 84006) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 84006) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 84006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock840 (.ordinary (.before ⟨nat_lit 84105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.5.0.p00010,1,1,e:kQ6SER.BAD,21]]") labelsDescBlock841) (.ordinary (.before ⟨nat_lit 84205,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.6.0.p,1,1,e:kQ6SER.BAD,21]]") (LocatedTree.node (lo := nat_lit 84206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock842 (.ordinary (.before ⟨nat_lit 84305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.6.0.p00,1,1,e:kQ6SER.BAD,21]]") labelsDescBlock843)) (.ordinary (.before ⟨nat_lit 84405, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.6.0.p0000,1,1,e:kQ6SER.B.6.0.p00001,21]]") (LocatedTree.node (lo := nat_lit
    84406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 84406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock844 (.ordinary (.before ⟨nat_lit 84505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.6.0.p00001,1,1,e:kQ6SER.BAD,21]]") labelsDescBlock845) (.ordinary (.before ⟨nat_lit 84605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.6.0.p00010,1,1,e:kQ6SER.BAD,23]]") (LocatedTree.node (lo := nat_lit 84606) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock846 (.ordinary (.before ⟨nat_lit 84705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.7.0.p,1,1,e:kQ6SER.BAD,23]]") labelsDescBlock847)))) (.ordinary (.before ⟨nat_lit 84805, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.7.0.p00,1,1,e:kQ6SER.BAD,23]]") (LocatedTree.node (lo := nat_lit 84806) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 84806) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 84806) (nl := nat_lit
    199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 84806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock848 (.ordinary (.before ⟨nat_lit 84905, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.7.0.p0000,1,1,e:kQ6SER.B.7.0.p00001,23]]") labelsDescBlock849) (.ordinary (.before ⟨nat_lit 85005, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.7.0.p00001,1,1,e:kQ6SER.BAD,23]]") (LocatedTree.node (lo := nat_lit 85006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock850
    (.ordinary (.before ⟨nat_lit 85105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.7.0.p00010,1,1,e:kQ6SER.BAD,25]]") labelsDescBlock851)) (.ordinary (.before ⟨nat_lit 85205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.8.0.p,1,1,e:kQ6SER.BAD,25]]") (LocatedTree.node (lo := nat_lit 85206) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 85206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock852 (.ordinary (.before ⟨nat_lit 85305,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.8.0.p00,1,1,e:kQ6SER.BAD,25]]") labelsDescBlock853) (.ordinary (.before ⟨nat_lit 85405, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.8.0.p0000,1,1,e:kQ6SER.B.8.0.p00001,25]]") (LocatedTree.node (lo := nat_lit 85406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock854 (.ordinary (.before ⟨nat_lit 85505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.8.0.p00001,1,1,e:kQ6SER.BAD,25]]") labelsDescBlock855))) (.ordinary
    (.before ⟨nat_lit 85605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.8.0.p00010,1,1,e:kQ6SER.BAD,2]]") (LocatedTree.node (lo := nat_lit 85606) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 85606) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 85606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock856 (.ordinary (.before ⟨nat_lit 85705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.9.0.p,1,1,e:kQ6SER.BAD,2]]")
    labelsDescBlock857) (.ordinary (.before ⟨nat_lit 85805, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.9.0.p00,1,1,e:kQ6SER.BAD,2]]") (LocatedTree.node (lo := nat_lit 85806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock858 (.ordinary (.before ⟨nat_lit 85905, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.9.0.p0000,1,1,e:kQ6SER.B.9.0.p00001,2]]") labelsDescBlock859)) (.ordinary (.before ⟨nat_lit 86005, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.B.9.0.p00001,1,1,e:kQ6SER.BAD,2]]") (LocatedTree.node (lo := nat_lit 86006) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 86006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock860 (.ordinary (.before ⟨nat_lit 86105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.B.9.0.p00010,1,1,e:kQ6SER.BAD,4]]") labelsDescBlock861) (.ordinary (.before ⟨nat_lit 86205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BAD,1,1,e:kQ6SER.BAD,4]]")
    (LocatedTree.node (lo := nat_lit 86206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock862 (.ordinary (.before ⟨nat_lit 86305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p0,1,1,e:kQ6SER.BODY.15.0.p01,4]]") labelsDescBlock863))))) (.ordinary (.before ⟨nat_lit 86405, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p001,1,1,e:kQ6SER.BODY.15.0.p0011,4]]") (LocatedTree.node (lo := nat_lit 86406) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo
    := nat_lit 86406) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 86406) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 86406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 86406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock864 (.ordinary (.before ⟨nat_lit 86505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p00110,1,0,e:kQ6SER.BODY.15.0.p,9]]") labelsDescBlock865) (.ordinary (.before ⟨nat_lit
    86605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p010,0,0,e:kQ6SER.BODY.15.0.p0100,10]]") (LocatedTree.node (lo := nat_lit 86606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock866 (.ordinary (.before ⟨nat_lit 86705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p01000,0,0,e:kQ6SER.BODY.15.0.p,10]]") labelsDescBlock867)) (.ordinary (.before ⟨nat_lit 86805, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.BODY.15.0.p0101,0,0,e:kQ6SER.BODY.15.0.p01010,10]]") (LocatedTree.node (lo := nat_lit 86806) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 86806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock868 (.ordinary (.before ⟨nat_lit 86905, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p01011,0,0,e:kQ6SER.BODY.15.0.p,10]]") labelsDescBlock869) (.ordinary (.before ⟨nat_lit 87005, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.BODY.15.0.p10,0,0,e:kQ6SER.BODY.15.0.p100,10]]") (LocatedTree.node (lo := nat_lit 87006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock870 (.ordinary (.before ⟨nat_lit 87105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p1000,0,0,e:kQ6SER.BODY.15.0.p10000,12]]") labelsDescBlock871))) (.ordinary (.before ⟨nat_lit 87205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p10001,0,0,e:kQ6SER.BODY.15.0.p,14]]") (LocatedTree.node (lo := nat_lit 87206)
    (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 87206) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 87206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock872 (.ordinary (.before ⟨nat_lit 87305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p10010,0,0,e:kQ6SER.BODY.15.0.p,16]]") labelsDescBlock873) (.ordinary (.before ⟨nat_lit 87405, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.BODY.15.0.p101,0,0,e:kQ6SER.BODY.15.0.p1010,16]]") (LocatedTree.node (lo := nat_lit 87406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock874 (.ordinary (.before ⟨nat_lit 87505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p10100,0,0,e:kQ6SER.BODY.15.0.p,1]]") labelsDescBlock875)) (.ordinary (.before ⟨nat_lit 87605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p1011,0,0,e:kQ6SER.BODY.15.0.p10110,1]]") (LocatedTree.node (lo := nat_lit 87606)
    (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 87606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock876 (.ordinary (.before ⟨nat_lit 87705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p10111,0,0,e:kQ6SER.BODY.15.0.p,21]]") labelsDescBlock877) (.ordinary (.before ⟨nat_lit 87805, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p110,0,0,e:kQ6SER.BODY.15.0.p1100,21]]") (LocatedTree.node (lo := nat_lit 87806) (nl := nat_lit 99) (nr :=
    nat_lit 99) labelsDescBlock878 (.ordinary (.before ⟨nat_lit 87905, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p11000,0,0,e:kQ6SER.BODY.15.0.p,2]]") labelsDescBlock879)))) (.ordinary (.before ⟨nat_lit 88005, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p1101,0,0,e:kQ6SER.BODY.15.0.p11010,2]]") (LocatedTree.node (lo := nat_lit 88006) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 88006) (nl := nat_lit 399) (nr := nat_lit 399)
    (LocatedTree.node (lo := nat_lit 88006) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 88006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock880 (.ordinary (.before ⟨nat_lit 88105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p11011,0,0,e:kQ6SER.BODY.15.0.p,5]]") labelsDescBlock881) (.ordinary (.before ⟨nat_lit 88205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p1110,0,0,e:kQ6SER.BODY.15.0.p11100,7]]") (LocatedTree.node (lo :=
    nat_lit 88206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock882 (.ordinary (.before ⟨nat_lit 88305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p11101,0,0,e:kQ6SER.BODY.15.0.p,9]]") labelsDescBlock883)) (.ordinary (.before ⟨nat_lit 88405, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.BODY.15.0.p11110,1,1,e:kQ6SER.BODY.15.0.p,10]]") (LocatedTree.node (lo := nat_lit 88406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 88406) (nl :=
    nat_lit 99) (nr := nat_lit 99) labelsDescBlock884 (.ordinary (.before ⟨nat_lit 88505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.D0.0.0.p,1,1,e:kQ6SER.BAD,10]]") labelsDescBlock885) (.ordinary (.before ⟨nat_lit 88605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.D0.0.0.p01,1,1,e:kQ6SER.BAD,10]]") (LocatedTree.node (lo := nat_lit 88606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock886 (.ordinary (.before ⟨nat_lit 88705, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "e,e:kQ6SER.D0.0.0.p0101,1,1,e:kQ6SER.D0.0.0.p01011,10]]") labelsDescBlock887))) (.ordinary (.before ⟨nat_lit 88805, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.D0.0.0.p01011,1,1,e:kQ6SER.BAD,10]]") (LocatedTree.node (lo := nat_lit 88806) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 88806) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 88806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock888 (.ordinary (.before ⟨nat_lit 88905,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.D1.0.0.p0,1,1,e:kQ6SER.D1.0.0.p01,10]]") labelsDescBlock889) (.ordinary (.before ⟨nat_lit 89005, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.D1.0.0.p010,1,1,e:kQ6SER.D1.0.0.p0101,10]]") (LocatedTree.node (lo := nat_lit 89006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock890 (.ordinary (.before ⟨nat_lit 89105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.D1.0.0.p01010,1,1,e:kQ6SER.BAD,10]]") labelsDescBlock891))
    (.ordinary (.before ⟨nat_lit 89205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.HEAD,1,1,e:kQ6SER.D0.0.0.p,10]]") (LocatedTree.node (lo := nat_lit 89206) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 89206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock892 (.ordinary (.before ⟨nat_lit 89305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.MARK.0.0.p0,1,1,e:kQ6SER.BAD,10]]") labelsDescBlock893) (.ordinary (.before ⟨nat_lit 89405,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.MARK.0.0.p000,1,1,e:kQ6SER.MARK.0.0.p0001,10]]") (LocatedTree.node (lo := nat_lit 89406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock894 (.ordinary (.before ⟨nat_lit 89505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "e,e:kQ6SER.MARK.0.0.p00010,1,1,e:kQ6SER.BAD,12]]") labelsDescBlock895))))))) (.ordinary (.before ⟨nat_lit 89605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.BAD,0,0,o:kPROBE6.BAD,9]]") (LocatedTree.node (lo :=
    nat_lit 89606) (nl := nat_lit 6399) (nr := nat_lit 6399) (LocatedTree.node (lo := nat_lit 89606) (nl := nat_lit 3199) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 89606) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 89606) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 89606) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 89606) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 89606) (nl :=
    nat_lit 99) (nr := nat_lit 99) labelsDescBlock896 (.ordinary (.before ⟨nat_lit 89705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.DONE.b1.seen1.p,0,0,o:kPROBE6.BAD,1]]") labelsDescBlock897) (.ordinary (.before ⟨nat_lit 89805, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.E.b0.seen1.p,1,1,o:kPROBE6.BAD,5]]") (LocatedTree.node (lo := nat_lit 89806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock898 (.ordinary (.before ⟨nat_lit 89905, Nat.le_of_ble_eq_true rfl⟩)
    .northReturn "o,o:kPROBE6.E.b0.seen1.p00,1,1,o:kPROBE6.E.b0.seen1.p001,19]]") labelsDescBlock899)) (.ordinary (.before ⟨nat_lit 90005, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.E.b0.seen1.p0010,0,0,o:kPROBE6.E.b0.seen1.p00100,2]]") (LocatedTree.node (lo := nat_lit 90006) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 90006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock900 (.ordinary (.before ⟨nat_lit 90105, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "o,o:kPROBE6.E.b1.seen1.p,0,0,o:kPROBE6.E.b1.seen1.p0,14]]") labelsDescBlock901) (.ordinary (.before ⟨nat_lit 90205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.E.b1.seen1.p0,1,1,o:kPROBE6.BAD,28]]") (LocatedTree.node (lo := nat_lit 90206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock902 (.ordinary (.before ⟨nat_lit 90305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.E.b1.seen1.p001,1,1,o:kPROBE6.BAD,13]]") labelsDescBlock903))) (.ordinary (.before ⟨nat_lit 90405,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.E.b1.seen1.p00100,0,0,o:kPROBE6.DONE.b1.seen1.p,23]]") (LocatedTree.node (lo := nat_lit 90406) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 90406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 90406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock904 (.ordinary (.before ⟨nat_lit 90505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.HEAD,1,1,o:kPROBE6.S.b1.seen0.p,9]]")
    labelsDescBlock905) (.ordinary (.before ⟨nat_lit 90605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b0.seen1.p0,1,1,o:kPROBE6.BAD,22]]") (LocatedTree.node (lo := nat_lit 90606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock906 (.ordinary (.before ⟨nat_lit 90705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b0.seen1.p000,0,0,o:kPROBE6.P.b0.seen1.p0000,6]]") labelsDescBlock907)) (.ordinary (.before ⟨nat_lit 90805, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "o,o:kPROBE6.P.b0.seen1.p00000,0,0,o:kPROBE6.P.b0.seen1.p,18]]") (LocatedTree.node (lo := nat_lit 90806) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 90806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock908 (.ordinary (.before ⟨nat_lit 90905, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b0.seen1.p00001,1,1,o:kPROBE6.BAD,3]]") labelsDescBlock909) (.ordinary (.before ⟨nat_lit 91005, Nat.le_of_ble_eq_true rfl⟩) .northReturn
    "o,o:kPROBE6.P.b0.seen1.p00010,1,1,o:kPROBE6.BAD,17]]") (LocatedTree.node (lo := nat_lit 91006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock910 (.ordinary (.before ⟨nat_lit 91105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b1.seen0.p0,0,0,o:kPROBE6.P.b1.seen0.p00,27]]") labelsDescBlock911)))) (.ordinary (.before ⟨nat_lit 91205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b1.seen0.p000,0,0,o:kPROBE6.P.b1.seen0.p0000,12]]") (LocatedTree.node (lo := nat_lit 91206)
    (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 91206) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 91206) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 91206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock912 (.ordinary (.before ⟨nat_lit 91305, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b1.seen0.p0000,1,0,o:kPROBE6.P.b1.seen0.p00001,23]]") labelsDescBlock913) (.ordinary (.before ⟨nat_lit 91405,
    Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b1.seen0.p00001,1,1,o:kPROBE6.BAD,10]]") (LocatedTree.node (lo := nat_lit 91406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock914 (.ordinary (.before ⟨nat_lit 91505, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b1.seen1.p0,0,0,o:kPROBE6.P.b1.seen1.p00,21]]") labelsDescBlock915)) (.ordinary (.before ⟨nat_lit 91605, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b1.seen1.p00,1,1,o:kPROBE6.BAD,7]]")
    (LocatedTree.node (lo := nat_lit 91606) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 91606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock916 (.ordinary (.before ⟨nat_lit 91705, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b1.seen1.p0000,1,0,o:kPROBE6.P.b1.seen1.p00001,18]]") labelsDescBlock917) (.ordinary (.before ⟨nat_lit 91805, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b1.seen1.p00001,0,0,o:kPROBE6.P.b0.seen1.p,4]]")
    (LocatedTree.node (lo := nat_lit 91806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock918 (.ordinary (.before ⟨nat_lit 91905, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.P.b1.seen1.p00010,0,0,o:kPROBE6.E.b1.seen1.p,16]]") labelsDescBlock919))) (.ordinary (.before ⟨nat_lit 92005, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.S.b1.seen0.p,1,1,o:kPROBE6.BAD,2]]") (LocatedTree.node (lo := nat_lit 92006) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit
    92006) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 92006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock920 (.ordinary (.before ⟨nat_lit 92105, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.S.b1.seen0.p00,1,1,o:kPROBE6.BAD,15]]") labelsDescBlock921) (.ordinary (.before ⟨nat_lit 92205, Nat.le_of_ble_eq_true rfl⟩) .northReturn "o,o:kPROBE6.S.b1.seen0.p0001,0,0,o:kPROBE6.S.b1.seen0.p00010,25]]") (LocatedTree.node (lo := nat_lit 92206) (nl := nat_lit 99)
    (nr := nat_lit 99) labelsDescBlock922 (.ordinary (.before ⟨nat_lit 92305, Nat.le_of_ble_eq_true rfl⟩) .northSa "e,e:kPROBE6.BAD,1]]") labelsDescBlock923)) (.ordinary (.before ⟨nat_lit 92405, Nat.le_of_ble_eq_true rfl⟩) .northSa "e,e:kQ6SER.A.1.0.p000,1]]") (LocatedTree.node (lo := nat_lit 92406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 92406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock924 (.ordinary (.before ⟨nat_lit 92505, Nat.le_of_ble_eq_true
    rfl⟩) .northSa "e,e:kQ6SER.A.12.1.p0000,1]]") labelsDescBlock925) (.ordinary (.before ⟨nat_lit 92605, Nat.le_of_ble_eq_true rfl⟩) .northSa "e,e:kQ6SER.A.2.0.p00000,1]]") (LocatedTree.node (lo := nat_lit 92606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock926 (.ordinary (.before ⟨nat_lit 92705, Nat.le_of_ble_eq_true rfl⟩) .northSa "e,e:kQ6SER.A.5.1.p00001,1]]") labelsDescBlock927))))) (.ordinary (.before ⟨nat_lit 92805, Nat.le_of_ble_eq_true rfl⟩) .northSa "e,e:kQ6SER.A.9.1.p,1]]")
    (LocatedTree.node (lo := nat_lit 92806) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 92806) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 92806) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 92806) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 92806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock928 (.ordinary (.before ⟨nat_lit 92905, Nat.le_of_ble_eq_true rfl⟩) .northSa
    "e,e:kQ6SER.B.13.0.p000,1]]") labelsDescBlock929) (.ordinary (.before ⟨nat_lit 93005, Nat.le_of_ble_eq_true rfl⟩) .northSa "e,e:kQ6SER.B.4.0.p0000,1]]") (LocatedTree.node (lo := nat_lit 93006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock930 (.ordinary (.before ⟨nat_lit 93105, Nat.le_of_ble_eq_true rfl⟩) .northSa "e,e:kQ6SER.B.9.0.p0000,1]]") labelsDescBlock931)) (.ordinary (.before ⟨nat_lit 93205, Nat.le_of_ble_eq_true rfl⟩) .northSa "e,e:kQ6SER.BODY.15.0.p1111,1]]")
    (LocatedTree.node (lo := nat_lit 93206) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 93206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock932 (.ordinary (.before ⟨nat_lit 93305, Nat.le_of_ble_eq_true rfl⟩) .northSa "o,o:kPROBE6.P.b1.seen0.p,1]]") labelsDescBlock933) (.ordinary (.before ⟨nat_lit 93405, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kPROBE6.E.b1.seen1.p00100,0,0,e:kPROBE6.DONE.b1.seen1.p,sb-sc]]") (LocatedTree.node (lo := nat_lit 93406) (nl :=
    nat_lit 99) (nr := nat_lit 99) labelsDescBlock934 (.ordinary (.before ⟨nat_lit 93505, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kPROBE6.P.b1.seen1.p0001,0,0,e:kPROBE6.P.b1.seen1.p00010,sb-sc]]") labelsDescBlock935))) (.ordinary (.before ⟨nat_lit 93605, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.A.10.0.p000,0,0,e:kQ6SER.A.10.0.p0000,sb-sc]]") (LocatedTree.node (lo := nat_lit 93606) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 93606) (nl := nat_lit 199) (nr
    := nat_lit 199) (LocatedTree.node (lo := nat_lit 93606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock936 (.ordinary (.before ⟨nat_lit 93705, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.A.12.0.p,0,0,e:kQ6SER.A.12.0.p0,sb-sc]]") labelsDescBlock937) (.ordinary (.before ⟨nat_lit 93805, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.A.13.1.p0000,0,1,e:kQ6SER.A.13.1.p00000,sb-sc]]") (LocatedTree.node (lo := nat_lit 93806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock938
    (.ordinary (.before ⟨nat_lit 93905, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.A.15.1.p0,0,0,e:kQ6SER.A.15.1.p00,sb-sc]]") labelsDescBlock939)) (.ordinary (.before ⟨nat_lit 94005, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.A.3.0.p00000,0,0,e:kQ6SER.B.3.0.p,sb-sc]]") (LocatedTree.node (lo := nat_lit 94006) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 94006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock940 (.ordinary (.before ⟨nat_lit 94105,
    Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.A.5.0.p00,0,0,e:kQ6SER.A.5.0.p000,sb-sc]]") labelsDescBlock941) (.ordinary (.before ⟨nat_lit 94205, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.A.6.1.p00001,0,0,e:kQ6SER.B.6.0.p,sb-sc]]") (LocatedTree.node (lo := nat_lit 94206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock942 (.ordinary (.before ⟨nat_lit 94305, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.A.8.1.p000,0,0,e:kQ6SER.A.8.1.p0000,sb-sc]]")
    labelsDescBlock943)))) (.ordinary (.before ⟨nat_lit 94405, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.B.1.0.p0001,0,0,e:kQ6SER.B.1.0.p00010,sb-sc]]") (LocatedTree.node (lo := nat_lit 94406) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 94406) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 94406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 94406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock944
    (.ordinary (.before ⟨nat_lit 94505, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.B.12.0.p00,0,0,e:kQ6SER.B.12.0.p000,sb-sc]]") labelsDescBlock945) (.ordinary (.before ⟨nat_lit 94605, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.B.14.0.p0001,0,0,e:kQ6SER.B.14.0.p00010,sb-sc]]") (LocatedTree.node (lo := nat_lit 94606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock946 (.ordinary (.before ⟨nat_lit 94705, Nat.le_of_ble_eq_true rfl⟩) .northStore
    "e,e:kQ6SER.B.3.0.p000,0,0,e:kQ6SER.B.3.0.p0000,sb-sc]]") labelsDescBlock947)) (.ordinary (.before ⟨nat_lit 94805, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.B.5.0.p00010,0,0,e:kQ6SER.B.6.0.p,sb-sc]]") (LocatedTree.node (lo := nat_lit 94806) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 94806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock948 (.ordinary (.before ⟨nat_lit 94905, Nat.le_of_ble_eq_true rfl⟩) .northStore
    "e,e:kQ6SER.B.8.0.p000,0,0,e:kQ6SER.B.8.0.p0000,sb-sc]]") labelsDescBlock949) (.ordinary (.before ⟨nat_lit 95005, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.BODY.15.0.p01,0,0,e:kQ6SER.BODY.15.0.p010,sb-sc]]") (LocatedTree.node (lo := nat_lit 95006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock950 (.ordinary (.before ⟨nat_lit 95105, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.BODY.15.0.p110,0,0,e:kQ6SER.BODY.15.0.p1100,sb-sc]]") labelsDescBlock951))) (.ordinary (.before
    ⟨nat_lit 95205, Nat.le_of_ble_eq_true rfl⟩) .northStore "e,e:kQ6SER.D1.0.0.p0101,0,0,e:kQ6SER.D1.0.0.p01010,sb-sc]]") (LocatedTree.node (lo := nat_lit 95206) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 95206) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 95206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock952 (.ordinary (.before ⟨nat_lit 95305, Nat.le_of_ble_eq_true rfl⟩) .northStore
    "o,o:kPROBE6.E.b1.seen1.p,1,1,o:kPROBE6.BAD,sa-sa2]]") labelsDescBlock953) (.ordinary (.before ⟨nat_lit 95405, Nat.le_of_ble_eq_true rfl⟩) .northStore "o,o:kPROBE6.P.b1.seen0.p0,0,0,o:kPROBE6.P.b1.seen0.p00,sa-sb]]") (LocatedTree.node (lo := nat_lit 95406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock954 (.ordinary (.before ⟨nat_lit 95505, Nat.le_of_ble_eq_true rfl⟩) .northStore "o,o:kPROBE6.S.b1.seen0.p0,1,1,o:kPROBE6.BAD,sb-sc]]") labelsDescBlock955)) (.ordinary (.before ⟨nat_lit
    95605, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kPROBE6.E.b1.seen1.p,0,0,e:kPROBE6.E.b1.seen1.p0,1,out]") (LocatedTree.node (lo := nat_lit 95606) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 95606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock956 (.ordinary (.before ⟨nat_lit 95705, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kPROBE6.P.b0.seen1.p00000,1,1,e:kPROBE6.BAD,1,out]") labelsDescBlock957) (.ordinary (.before ⟨nat_lit 95805, Nat.le_of_ble_eq_true
    rfl⟩) .northBridge "e,e:kPROBE6.P.b1.seen1.p00,0,0,e:kPROBE6.P.b1.seen1.p000,1,out]") (LocatedTree.node (lo := nat_lit 95806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock958 (.ordinary (.before ⟨nat_lit 95905, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kPROBE6.S.b1.seen0.p00010,1,1,e:kPROBE6.BAD,1,out]") labelsDescBlock959)))))) (.ordinary (.before ⟨nat_lit 96005, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.1.1.p00000,0,0,e:kQ6SER.B.1.0.p,1,out]") (LocatedTree.node (lo
    := nat_lit 96006) (nl := nat_lit 3199) (nr := nat_lit 3199) (LocatedTree.node (lo := nat_lit 96006) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 96006) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 96006) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 96006) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 96006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock960 (.ordinary (.before
    ⟨nat_lit 96105, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.10.1.p000,1,1,e:kQ6SER.BAD,1,out]") labelsDescBlock961) (.ordinary (.before ⟨nat_lit 96205, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.11.1.p00,0,0,e:kQ6SER.A.11.1.p000,1,out]") (LocatedTree.node (lo := nat_lit 96206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock962 (.ordinary (.before ⟨nat_lit 96305, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.12.1.p,1,1,e:kQ6SER.BAD,1,out]")
    labelsDescBlock963)) (.ordinary (.before ⟨nat_lit 96405, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.13.0.p00001,0,0,e:kQ6SER.B.13.0.p,1,out]") (LocatedTree.node (lo := nat_lit 96406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 96406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock964 (.ordinary (.before ⟨nat_lit 96505, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.14.0.p0000,1,0,e:kQ6SER.A.14.0.p00001,1,out]") labelsDescBlock965) (.ordinary
    (.before ⟨nat_lit 96605, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.15.0.p000,0,0,e:kQ6SER.A.15.0.p0000,1,out]") (LocatedTree.node (lo := nat_lit 96606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock966 (.ordinary (.before ⟨nat_lit 96705, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.2.0.p0,1,1,e:kQ6SER.BAD,1,out]") labelsDescBlock967))) (.ordinary (.before ⟨nat_lit 96805, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.3.0.p,0,0,e:kQ6SER.A.3.0.p0,1,out]")
    (LocatedTree.node (lo := nat_lit 96806) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 96806) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 96806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock968 (.ordinary (.before ⟨nat_lit 96905, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.3.1.p00000,1,1,e:kQ6SER.BAD,1,out]") labelsDescBlock969) (.ordinary (.before ⟨nat_lit 97005, Nat.le_of_ble_eq_true rfl⟩) .northBridge
    "e,e:kQ6SER.A.4.1.p0000,0,1,e:kQ6SER.A.4.1.p00000,1,out]") (LocatedTree.node (lo := nat_lit 97006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock970 (.ordinary (.before ⟨nat_lit 97105, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.5.1.p00,1,1,e:kQ6SER.BAD,1,out]") labelsDescBlock971)) (.ordinary (.before ⟨nat_lit 97205, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.6.1.p0,0,0,e:kQ6SER.A.6.1.p00,1,out]") (LocatedTree.node (lo := nat_lit 97206) (nl := nat_lit 199) (nr :=
    nat_lit 199) (LocatedTree.node (lo := nat_lit 97206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock972 (.ordinary (.before ⟨nat_lit 97305, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.7.0.p00001,1,1,e:kQ6SER.BAD,1,out]") labelsDescBlock973) (.ordinary (.before ⟨nat_lit 97405, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.8.0.p00000,0,0,e:kQ6SER.B.8.0.p,1,out]") (LocatedTree.node (lo := nat_lit 97406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock974 (.ordinary
    (.before ⟨nat_lit 97505, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.A.9.0.p000,1,1,e:kQ6SER.BAD,1,out]") labelsDescBlock975)))) (.ordinary (.before ⟨nat_lit 97605, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.B.1.0.p00,0,0,e:kQ6SER.B.1.0.p000,1,out]") (LocatedTree.node (lo := nat_lit 97606) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 97606) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 97606) (nl := nat_lit 199) (nr :=
    nat_lit 199) (LocatedTree.node (lo := nat_lit 97606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock976 (.ordinary (.before ⟨nat_lit 97705, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.B.10.0.p0000,1,1,e:kQ6SER.B.10.0.p00001,1,out]") labelsDescBlock977) (.ordinary (.before ⟨nat_lit 97805, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.B.11.0.p0001,0,0,e:kQ6SER.B.11.0.p00010,1,out]") (LocatedTree.node (lo := nat_lit 97806) (nl := nat_lit 99) (nr := nat_lit 99)
    labelsDescBlock978 (.ordinary (.before ⟨nat_lit 97905, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.B.12.0.p00011,1,1,e:kQ6SER.BAD,1,out]") labelsDescBlock979)) (.ordinary (.before ⟨nat_lit 98005, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.B.14.0.p00,0,0,e:kQ6SER.B.14.0.p000,1,out]") (LocatedTree.node (lo := nat_lit 98006) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 98006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock980 (.ordinary (.before
    ⟨nat_lit 98105, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.B.15.0.p0000,1,1,e:kQ6SER.B.15.0.p00001,1,out]") labelsDescBlock981) (.ordinary (.before ⟨nat_lit 98205, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.B.2.0.p00010,0,0,e:kQ6SER.B.3.0.p,1,out]") (LocatedTree.node (lo := nat_lit 98206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock982 (.ordinary (.before ⟨nat_lit 98305, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.B.4.0.p,1,1,e:kQ6SER.BAD,1,out]")
    labelsDescBlock983))) (.ordinary (.before ⟨nat_lit 98405, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.B.5.0.p000,0,0,e:kQ6SER.B.5.0.p0000,1,out]") (LocatedTree.node (lo := nat_lit 98406) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 98406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 98406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock984 (.ordinary (.before ⟨nat_lit 98505, Nat.le_of_ble_eq_true rfl⟩) .northBridge
    "e,e:kQ6SER.B.6.0.p00000,1,1,e:kQ6SER.BAD,1,out]") labelsDescBlock985) (.ordinary (.before ⟨nat_lit 98605, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.B.7.0.p00010,0,0,e:kQ6SER.B.8.0.p,1,out]") (LocatedTree.node (lo := nat_lit 98606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock986 (.ordinary (.before ⟨nat_lit 98705, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.B.9.0.p,1,1,e:kQ6SER.BAD,1,out]") labelsDescBlock987)) (.ordinary (.before ⟨nat_lit 98805,
    Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.BODY.15.0.p00,0,0,e:kQ6SER.BODY.15.0.p000,1,out]") (LocatedTree.node (lo := nat_lit 98806) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 98806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock988 (.ordinary (.before ⟨nat_lit 98905, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.BODY.15.0.p01011,1,1,e:kQ6SER.BAD,1,out]") labelsDescBlock989) (.ordinary (.before ⟨nat_lit 99005, Nat.le_of_ble_eq_true rfl⟩)
    .northBridge "e,e:kQ6SER.BODY.15.0.p10101,0,0,e:kQ6SER.BODY.15.0.p,1,out]") (LocatedTree.node (lo := nat_lit 99006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock990 (.ordinary (.before ⟨nat_lit 99105, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.BODY.15.0.p111,1,0,e:kQ6SER.BODY.15.0.p1111,1,out]") labelsDescBlock991))))) (.ordinary (.before ⟨nat_lit 99205, Nat.le_of_ble_eq_true rfl⟩) .northBridge "e,e:kQ6SER.D0.0.0.p01011,0,0,e:kQ6SER.D1.0.0.p,1,out]") (LocatedTree.node (lo :=
    nat_lit 99206) (nl := nat_lit 1599) (nr := nat_lit 1599) (LocatedTree.node (lo := nat_lit 99206) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 99206) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 99206) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 99206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock992 (.ordinary (.before ⟨nat_lit 99305, Nat.le_of_ble_eq_true rfl⟩) .northBridge
    "e,e:kQ6SER.MARK.0.0.p000,1,1,e:kQ6SER.MARK.0.0.p0001,1,out]") labelsDescBlock993) (.ordinary (.before ⟨nat_lit 99405, Nat.le_of_ble_eq_true rfl⟩) .northBridge "o,o:kPROBE6.E.b1.seen1.p,0,0,o:kPROBE6.E.b1.seen1.p0,1,out]") (LocatedTree.node (lo := nat_lit 99406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock994 (.ordinary (.before ⟨nat_lit 99505, Nat.le_of_ble_eq_true rfl⟩) .northBridge "o,o:kPROBE6.P.b0.seen1.p00000,1,1,o:kPROBE6.BAD,1,out]") labelsDescBlock995)) (.ordinary (.before
    ⟨nat_lit 99605, Nat.le_of_ble_eq_true rfl⟩) .northBridge "o,o:kPROBE6.P.b1.seen1.p00,0,0,o:kPROBE6.P.b1.seen1.p000,1,out]") (LocatedTree.node (lo := nat_lit 99606) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 99606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock996 (.ordinary (.before ⟨nat_lit 99705, Nat.le_of_ble_eq_true rfl⟩) .northBridge "o,o:kPROBE6.S.b1.seen0.p00010,1,1,o:kPROBE6.BAD,1,out]") labelsDescBlock997) (.ordinary (.betweenContinue ⟨nat_lit 90,
    Nat.le_of_ble_eq_true rfl⟩) .resetDormantEven "Q6SER.A.12.0.p00") (LocatedTree.node (lo := nat_lit 99806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock998 (.ordinary (.betweenContinue ⟨nat_lit 190, Nat.le_of_ble_eq_true rfl⟩) .resetDormantEven "Q6SER.A.5.0.p") labelsDescBlock999))) (.ordinary (.betweenContinue ⟨nat_lit 290, Nat.le_of_ble_eq_true rfl⟩) .resetDormantEven "Q6SER.B.12.0.p000") (LocatedTree.node (lo := nat_lit 100006) (nl := nat_lit 399) (nr := nat_lit 399)
    (LocatedTree.node (lo := nat_lit 100006) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 100006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock1000 (.ordinary (.betweenContinue ⟨nat_lit 390, Nat.le_of_ble_eq_true rfl⟩) .resetDormantEven "Q6SER.B.8.0.p00") labelsDescBlock1001) (.continueOdd) (LocatedTree.node (lo := nat_lit 100206) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock1002 (.ordinary (.afterContinue ⟨nat_lit 99, Nat.le_of_ble_eq_true rfl⟩) .down
    "c43-r1-north[north17[base,branch[e,e:kQ6SER.P.15.0.p0000,1]]]]") labelsDescBlock1003)) (.ordinary (.afterContinue ⟨nat_lit 199, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,even-drop[e,e:kQ6SER.E.15.0.p0010,1,1,e:kQ6SER.BAD,0]]]]") (LocatedTree.node (lo := nat_lit 100406) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 100406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock1004 (.ordinary (.afterContinue ⟨nat_lit 299, Nat.le_of_ble_eq_true rfl⟩)
    .down "c43-r1-north[north17[base,even-jog[e,e:kQ6SER.P.15.0.p0000,1,1,e:kQ6SER.P.15.0.p00001,0]]]]") labelsDescBlock1005) (.ordinary (.afterContinue ⟨nat_lit 399, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,lo[e,e:kQ6SER.P.15.0.p0000,2]]]]") (LocatedTree.node (lo := nat_lit 100606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock1006 (.ordinary (.afterContinue ⟨nat_lit 499, Nat.le_of_ble_eq_true rfl⟩) .down
    "c43-r1-north[north17[base,np[e,e:kQ6SER.BODY.15.0.p00010,1,1,e:kQ6SER.BAD,7]]]]") labelsDescBlock1007)))) (.ordinary (.afterContinue ⟨nat_lit 599, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,np[e,e:kQ6SER.E.15.0.p00,0,0,e:kQ6SER.BAD,16]]]]") (LocatedTree.node (lo := nat_lit 100806) (nl := nat_lit 799) (nr := nat_lit 799) (LocatedTree.node (lo := nat_lit 100806) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 100806) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 100806) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock1008 (.ordinary (.afterContinue ⟨nat_lit 699, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,np[e,e:kQ6SER.E.15.0.p00100,0,0,e:kQ6SER.DONE.15.0.p,9]]]]") labelsDescBlock1009) (.ordinary (.afterContinue ⟨nat_lit 799, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,np[e,e:kQ6SER.P.15.0.p00,1,1,e:kQ6SER.BAD,7]]]]") (LocatedTree.node (lo := nat_lit 101006) (nl := nat_lit 99) (nr
    := nat_lit 99) labelsDescBlock1010 (.ordinary (.afterContinue ⟨nat_lit 899, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,np[e,e:kQ6SER.P.15.0.p00001,0,0,e:kQ6SER.P.15.0.p,16]]]]") labelsDescBlock1011)) (.ordinary (.afterContinue ⟨nat_lit 999, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,q[e,e:kQ6SER.E.15.0.p0010,1]]]]") (LocatedTree.node (lo := nat_lit 101206) (nl := nat_lit 199) (nr := nat_lit 199) (LocatedTree.node (lo := nat_lit 101206) (nl := nat_lit 99) (nr
    := nat_lit 99) labelsDescBlock1012 (.ordinary (.afterContinue ⟨nat_lit 1099, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,return[e,e:kQ6SER.BODY.15.0.p0001,1,1,e:kQ6SER.BAD,18]]]]") labelsDescBlock1013) (.ordinary (.afterContinue ⟨nat_lit 1199, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,return[e,e:kQ6SER.DONE.15.0.p,1,1,e:kQ6SER.BAD,21]]]]") (LocatedTree.node (lo := nat_lit 101406) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock1014 (.ordinary
    (.afterContinue ⟨nat_lit 1299, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,return[e,e:kQ6SER.E.15.0.p0,1,1,e:kQ6SER.BAD,25]]]]") labelsDescBlock1015))) (.ordinary (.afterContinue ⟨nat_lit 1399, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,return[e,e:kQ6SER.E.15.0.p001,1,1,e:kQ6SER.BAD,4]]]]") (LocatedTree.node (lo := nat_lit 101606) (nl := nat_lit 399) (nr := nat_lit 399) (LocatedTree.node (lo := nat_lit 101606) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 101606) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock1016 (.ordinary (.afterContinue ⟨nat_lit 1499, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,return[e,e:kQ6SER.E.15.0.p00100,1,1,e:kQ6SER.BAD,9]]]]") labelsDescBlock1017) (.ordinary (.afterContinue ⟨nat_lit 1599, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,return[e,e:kQ6SER.P.15.0.p00,0,0,e:kQ6SER.P.15.0.p000,13]]]]") (LocatedTree.node (lo := nat_lit 101806) (nl :=
    nat_lit 99) (nr := nat_lit 99) labelsDescBlock1018 (.ordinary (.afterContinue ⟨nat_lit 1699, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,return[e,e:kQ6SER.P.15.0.p0000,0,0,e:kQ6SER.P.15.0.p00000,17]]]]") labelsDescBlock1019)) (.ordinary (.afterContinue ⟨nat_lit 1799, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,return[e,e:kQ6SER.P.15.0.p00001,0,0,e:kQ6SER.P.15.0.p,20]]]]") (LocatedTree.node (lo := nat_lit 102006) (nl := nat_lit 199) (nr := nat_lit 199)
    (LocatedTree.node (lo := nat_lit 102006) (nl := nat_lit 99) (nr := nat_lit 99) labelsDescBlock1020 (.ordinary (.afterContinue ⟨nat_lit 1899, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,return[e,e:kQ6SER.P.15.0.p00010,0,0,e:kQ6SER.E.15.0.p,24]]]]") labelsDescBlock1021) (.ordinary (.afterContinue ⟨nat_lit 1999, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[base,store[e,e:kQ6SER.E.15.0.p001,0,0,e:kQ6SER.E.15.0.p0010,sb-sc]]]]") (LocatedTree.node (lo := nat_lit 102206) (nl
    := nat_lit 99) (nr := nat_lit 99) labelsDescBlock1022 (.ordinary (.afterContinue ⟨nat_lit 2099, Nat.le_of_ble_eq_true rfl⟩) .down "c43-r1-north[north17[bridge,e,e:kQ6SER.E.15.0.p00,1,1,e:kQ6SER.E.15.0.p001,0,out]]]") labelsDescBlock1023))))))))))

noncomputable def labelsTree : T String := labelsDescTree.render render

noncomputable def labelAt (i : Nat) : String := (labelsTree.get? i).getD ""

end Tile.Construction.Prefix.EvenLabelData



end

-- source: Tile.Construction.Prefix.ReaderChainJoin
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainJoin

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderRetFrame

open Tile.Construction.Prefix.ReaderBackwriteProducer

open Tile.Construction.Probe.Word

/-- The finite delivered-word data for one Q6SER instance: the header bits,
the fifteen-counter block, the BODY symbols, and the probe digits, together
with the two length couplings (`full_length`, `probe_length`) that pin the
first Q6SER station to column zero and fix the probe's lower-store interval.
`qdone` alone does not identify those intervals; the explicit lengths do. -/
structure DeliveredInput (C M : ℕ) where
  /-- First header direction bit. -/
  d0 : Bool
  /-- Second header direction bit. -/
  d1 : Bool
  /-- The first counter's separator mark. -/
  mark : Bool
  /-- The first counter. -/
  counter0 : List (Bool × Bool)
  /-- The fourteen further counter fields. -/
  fields : List (Bool × List (Bool × Bool))
  /-- The BODY symbols. -/
  body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol
  /-- The probe digits. -/
  ds : List Bool
  /-- The ABI fixes exactly fourteen further counter fields (fifteen total). -/
  fields_length : fields.length = 14
  /-- The probe row is nonempty. -/
  digits_nonempty : ds ≠ []
  /-- The complete delivered word has length `C + 2`: the first Q6SER station
  is precisely column zero. -/
  full_length :
    (Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord
      d0 d1 mark counter0 fields body ds).length = C + 2
  /-- The row-zero probe word has length `M + 2`: fixes the lower-store
  interval the probe coupling needs. -/
  probe_length :
    (Tile.Construction.Probe.Word.probeWord (Tile.Construction.Probe.Word.rowWord ds 0)).length =
        M + 2

/-- The complete delivered Q6SER input word, including its leading bit. -/
def DeliveredInput.word {C M : ℕ}
    (I : DeliveredInput C M) : List Bool :=
  Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord I.d0 I.d1 I.mark
    I.counter0 I.fields I.body I.ds

/-- The delivered word with its leading bit removed, matching the row
producer's `b :: w` interface (`I.word = true :: I.tailBits` definitionally). -/
def DeliveredInput.tailBits {C M : ℕ}
    (I : DeliveredInput C M) : List Bool :=
  Tile.Construction.Prefix.ReaderTriggerWord.deliveredTail I.d0 I.d1 I.mark
    I.counter0 I.fields I.body I.ds

end

end Tile.Construction.Prefix.ReaderChainJoin



end

-- source: Tile.Construction.Prefix.ReturnInternal
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

/-- A path tag k denotes source returnPath(k+1); bridge tags retain their side. -/
inductive InternalPort where
  | path (k : Nat)
  | bridge (out : Bool)
  deriving DecidableEq

def northKey : NorthPort → Option (Bool × State × Bool × InternalPort)
  | .returnPath tr (k+1) => some (tr.parity,tr.current,tr.readBit,.path k)
  | .bridge tr 1 out => some (tr.parity,tr.current,tr.readBit,.bridge out)
  | _ => none

/-- Decode exactly the optional downDown layer used by native return labels. -/
def internalKey : Label → Option (Bool × State × Bool × InternalPort)
  | .north n => northKey n
  | .downDown (.north n) => northKey n
  | _ => none

/-- Canonical source spelling of an internal native-return port. -/
def internalLabel (s : State) (b : Bool) (k : InternalPort) : Label :=
  let raw := match k with
    | .path n => Label.north (.returnPath (transition true s b) (n+1))
    | .bridge out => Label.north (.bridge (transition true s b) 1 out)
  if hasTail s then .downDown raw else raw

def NoInternal (t : PhysicalTile 3 Label) : Prop :=
  ∀ d,(t d).bind internalKey=none

def FromState (s : State) (b : Bool)
    (key : Option (Bool × State × Bool × InternalPort)) : Prop :=
  key=none ∨ ∃ k,key=some (true,s,b,k)

end Tile.Construction.Prefix.ReturnInternal



end

-- source: Tile.Construction.Prefix.StationRouteReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRouteReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

/-- Retain reader LN identities through the private tail wrapper. This
projection is used only to exclude non-reader source labels. -/
def lnKey : Label → Option (Parity × State × Fin 2)
  | .north (.ln p s i) => some (p,s,i)
  | .downDown l => lnKey l
  | _ => none

/-- Every face avoids the LN namespace, even through tail wrapping. -/
def NoLN (t : PhysicalTile 3 Label) : Prop :=
  ∀ e, (t e).bind lnKey = none

/-- The actual LU output/LN input label, including the tail wrapper. -/
def lnPort (s : State) : Label :=
  if hasTail s then .downDown (.north (.ln true s 0)) else .north (.ln true s 0)

/-- The second reader edge, from LN to PB, uses the other LN namespace port. -/
def pbPort (s : State) : Label :=
  if hasTail s then .downDown (.north (.ln true s 1)) else .north (.ln true s 1)

end Tile.Construction.Prefix.StationRouteReceivers



end

-- source: Tile.Construction.Prefix.ReaderRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

inductive Input where
  | bl | en | branch (b : Bool) | back (b : Bool) | low (b : Bool)
  deriving DecidableEq, Fintype

/-- Semantic reader-input tags, retained through the tail wrapper. -/
def inputKey : Label → Option (Parity × State × Input)
  | .north (.bi p s) => some (p,s,.bl)
  | .north (.cp p s) => some (p,s,.en)
  | .north (.branch p s b) => some (p,s,.branch b)
  | .north (.q p s b) => some (p,s,.back b)
  | .north (.d p s b) => some (p,s,.low b)
  | .downDown l => inputKey l
  | _ => none

def NoInput (t : PhysicalTile 3 Label) : Prop := ∀e,(t e).bind inputKey=none

def rawInput (s : State) : Input → Label
  | .bl => .north (.bi true s)
  | .en => .north (.cp true s)
  | .branch b => .north (.branch true s b)
  | .back b => .north (.q true s b)
  | .low b => .north (.d true s b)

def inputLabel (s : State) (k : Input) : Label :=
  if hasTail s then .downDown (rawInput s k) else rawInput s k

def inputFace : Input → Direction 3
  | .bl => zp | .en => xm | .back _ => xp
  | .branch b => if b then ym else yp
  | .low b => if b then ym else yp

def inputRole : Input → Role
  | .bl => .bl | .en => .en | .branch _ => .branch
  | .back _ => .branchBack | .low _ => .branchLow

def inputBit : Input → Bool
  | .bl | .en => false
  | .branch b | .back b | .low b => b

def receiver (s : State) (k : Input) : PhysicalTile 3 Label :=
  readerTile true s (inputBit k) (inputRole k)

end Tile.Construction.Prefix.ReaderRoute



end

-- source: Tile.Construction.Prefix.OddContinuation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddContinuation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.NativeReturn (Pt toward)

def edgeKey : Tile.Construction.Prefix.PrefixStructuralReader.Label → Option Bool
  | .markEdge true _ _ => some false
  | .backwriteEdge _ => some true
  | _ => none

def prefixOccupied {n : Nat} (base : Finset (Position 3))
    (move : Fin n → Position 3 ×
        PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (j : Nat) : Finset (Position 3) :=
  base ∪ ((Finset.univ.filter (fun i : Fin n => i.val < j)).image (fun i => (move i).1))

end Tile.Construction.Prefix.OddContinuation



end

-- source: Tile.Construction.Prefix.ReturnLoReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnLoReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ReturnLoTransition

def northLoKey : NorthPort → Option State
  | .lo true s 0 => some s
  | _ => none

def loKey : Label → Option State
  | .north n => northLoKey n
  | .downDown (.north n) => northLoKey n
  | _ => none

def NoLo (t : PhysicalTile 3 Label) : Prop := ∀ d,(t d).bind loKey=none

end Tile.Construction.Prefix.ReturnLoReceiver



end

-- source: Tile.Construction.Prefix.StringLo3
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StringLo3

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling

def Lo3Safe : Label → Prop
  | .north (.lo true _ n) => n < 3
  | _ => True

def NoLo3Zm (t : PhysicalTile 3 Label) : Prop :=
  ∀ l, t zm = some l → Lo3Safe l

def tailNameClass (name : String) : Bool :=
  name.startsWith "Q6SER.DONE." ||
    name.startsWith "Q6SER.P.15.0.p" ||
    name.startsWith "Q6SER.E.15.0.p" ||
    name.startsWith "Q6SER.BODY.15.0.p000"

end Tile.Construction.Prefix.StringLo3



end

-- source: Tile.Construction.Prefix.StockLabels
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockLabels

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.StockStates

/-- Radix of a state field (`encS s < stateRadix`). -/
abbrev stateRadix : Nat := 54 * 63

/-- Radix of a natural-number edge field. -/
abbrev natRadix : Nat := 1024

def b2n (b : Bool) : Nat := if b then 1 else 0

def n2b (n : Nat) : Bool := n % 2 == 1

def encPS (p : Bool) (s : State) : Nat := b2n p * stateRadix + encS s

def decPS (c : Nat) : Option (Bool × State) :=
  (decS (c % stateRadix)).map fun s => (n2b (c / stateRadix), s)

def encTr (tr : Transition) : Nat :=
  ((encPS tr.parity tr.current * 2 + b2n tr.readBit) * 2 + b2n tr.writtenBit) * stateRadix +
    encS tr.next

def decTr (c : Nat) : Option Transition :=
  match decPS (c / stateRadix / 4), decS (c % stateRadix) with
  | some (p, s), some t => some ⟨p, s, n2b (c / stateRadix / 2), n2b (c / stateRadix), t⟩
  | _, _ => none

def fin2 (n : Nat) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

def encStoreEdge : StoreEdge → Nat
  | .saSa2 => 0 | .saSb => 1 | .sbSc => 2

def decStoreEdge (n : Nat) : StoreEdge :=
  if n % 3 = 0 then .saSa2 else if n % 3 = 1 then .saSb else .sbSc

/-- Tag (below 16) and payload of a north port. -/
def encNorth : NorthPort → Nat × Nat
  | .lo p s n => (0, encPS p s * natRadix + n % natRadix)
  | .ln p s e => (1, encPS p s * 2 + e.val)
  | .bi p s => (2, encPS p s)
  | .cp p s => (3, encPS p s)
  | .branch p s b => (4, encPS p s * 2 + b2n b)
  | .q p s b => (5, encPS p s * 2 + b2n b)
  | .d p s b => (6, encPS p s * 2 + b2n b)
  | .sa p s b => (7, encPS p s * 2 + b2n b)
  | .store tr e => (8, encTr tr * 3 + encStoreEdge e)
  | .northPath tr n => (9, encTr tr * natRadix + n % natRadix)
  | .evenJog tr e => (10, encTr tr * 2 + e.val)
  | .evenDrop tr e => (11, encTr tr * 2 + e.val)
  | .oddRepair tr n => (12, encTr tr * natRadix + n % natRadix)
  | .returnPath tr n => (13, encTr tr * natRadix + n % natRadix)
  | .bridge tr k o => (14, (encTr tr * 2 + k.val) * 2 + b2n o)

def decNorth (tag c : Nat) : Option NorthPort :=
  let ps (k : Nat) := decPS (c / k)
  match tag with
  | 0 => (ps natRadix).map fun (p, s) => .lo p s (c % natRadix)
  | 1 => (ps 2).map fun (p, s) => .ln p s (fin2 c)
  | 2 => (ps 1).map fun (p, s) => .bi p s
  | 3 => (ps 1).map fun (p, s) => .cp p s
  | 4 => (ps 2).map fun (p, s) => .branch p s (n2b c)
  | 5 => (ps 2).map fun (p, s) => .q p s (n2b c)
  | 6 => (ps 2).map fun (p, s) => .d p s (n2b c)
  | 7 => (ps 2).map fun (p, s) => .sa p s (n2b c)
  | 8 => (decTr (c / 3)).map fun tr => .store tr (decStoreEdge c)
  | 9 => (decTr (c / natRadix)).map fun tr => .northPath tr (c % natRadix)
  | 10 => (decTr (c / 2)).map fun tr => .evenJog tr (fin2 c)
  | 11 => (decTr (c / 2)).map fun tr => .evenDrop tr (fin2 c)
  | 12 => (decTr (c / natRadix)).map fun tr => .oddRepair tr (c % natRadix)
  | 13 => (decTr (c / natRadix)).map fun tr => .returnPath tr (c % natRadix)
  | 14 => (decTr (c / 4)).map fun tr => .bridge tr (fin2 (c / 2)) (n2b c)
  | _ => none

def encPort : GuidePort → Nat
  | .entrance => 0 | .edge i => i.val + 1 | .fork => 63

def decPort (n : Nat) : GuidePort :=
  if n = 0 then .entrance
  else if h : n - 1 < 62 then .edge ⟨n - 1, h⟩ else .fork

def encKey : ResetKey → Nat
  | .complete => 0 | .dormant s => encS s + 1

def decKey (n : Nat) : Option ResetKey :=
  if n = 0 then some .complete else (decS (n - 1)).map .dormant

/-- **Label code**: tag `< 32` plus `32 *` payload. -/
def enc : Label → Nat
  | .north port => (encNorth port).1 + 32 * (encNorth port).2
  | .downDown l => 15 + 32 * enc l
  | .entryRoute => 16
  | .guide p t port => 17 + 32 * (encPS p t * 64 + encPort port)
  | .resetStart p key => 18 + 32 * (encKey key * 2 + b2n p)
  | .doubleIn p s b => 19 + 32 * (encPS p s * 2 + b2n b)
  | .doubleOut p s b => 20 + 32 * (encPS p s * 2 + b2n b)
  | .doubleEdge p s b i => 21 + 32 * ((encPS p s * 2 + b2n b) * 29 + i.val)
  | .markIn p t => 22 + 32 * encPS p t
  | .markEdge p t i => 23 + 32 * (encPS p t * natRadix + i % natRadix)
  | .backwriteIn => 24
  | .backwriteEdge i => 25 + 32 * i.val
  | .backwriteResume => 26

/-- Decoding with a nesting fuel (`downDown` is the only recursive constructor). -/
def decF : Nat → Nat → Option Label
  | fuel, c =>
    let tag := c % 32
    let x := c / 32
    if tag < 15 then (decNorth tag x).map .north
    else if tag = 15 then
      match fuel with
      | 0 => none
      | f + 1 => (decF f x).map .downDown
    else if tag = 16 then (if x = 0 then some .entryRoute else none)
    else if tag = 17 then (decPS (x / 64)).map fun (p, t) => .guide p t (decPort (x % 64))
    else if tag = 18 then (decKey (x / 2)).map fun k => .resetStart (n2b x) k
    else if tag = 19 then (decPS (x / 2)).map fun (p, s) => .doubleIn p s (n2b x)
    else if tag = 20 then (decPS (x / 2)).map fun (p, s) => .doubleOut p s (n2b x)
    else if tag = 21 then
      (decPS (x / 29 / 2)).map fun (p, s) =>
        .doubleEdge p s (n2b (x / 29)) ⟨x % 29, Nat.mod_lt _ (by decide)⟩
    else if tag = 22 then (decPS x).map fun (p, t) => .markIn p t
    else if tag = 23 then (decPS (x / natRadix)).map fun (p, t) => .markEdge p t (x % natRadix)
    else if tag = 24 then (if x = 0 then some .backwriteIn else none)
    else if tag = 25 then (if h : x < 533 then some (.backwriteEdge ⟨x, h⟩) else none)
    else if tag = 26 then (if x = 0 then some .backwriteResume else none)
    else none

def dec (c : Nat) : Option Label := decF 2 c

def smallN : NorthPort → Bool
  | .lo _ _ n => decide (n < natRadix)
  | .northPath _ n => decide (n < natRadix)
  | .oddRepair _ n => decide (n < natRadix)
  | .returnPath _ n => decide (n < natRadix)
  | _ => true

def smallF : Nat → Label → Bool
  | _, .north p => smallN p
  | 0, .downDown _ => false
  | f + 1, .downDown l => smallF f l
  | _, .markEdge _ _ i => decide (i < natRadix)
  | _, _ => true

/-- The labels `dec` inverts. -/
def small (l : Label) : Bool := smallF 2 l

end Tile.Construction.Prefix.StockLabels



end

-- source: Tile.Construction.Prefix.ReturnRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

/-- Isolate the native return patch namespace from all wrapped north labels. -/
def tailKey : Label → Option (Bool × State × Bool)
  | .doubleOut p s b => some (p,s,b)
  | _ => none

/-- A source tile has no unwrapped tail-return port on any face. -/
def NoTailReturn (t : PhysicalTile 3 Label) : Prop :=
  ∀ d,(t d).bind tailKey=none

end Tile.Construction.Prefix.ReturnRoute



end

-- source: Tile.Construction.Prefix.EvenCodebookPremises
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ECodebook

/-- The statement `Q6ECodebook.Facts` proves by the kernel check. -/
def CodebookShape : Prop :=
  ∀ k : Nat, Tile.Construction.Prefix.EvenLabelData.labelAt k = "" ∨
      Shape (Tile.Construction.Prefix.EvenLabelData.labelAt k)

namespace Hard

end Hard

namespace BF

def Sep (p : String) : Prop :=
  ¬ p.toList <+: ("c43-r1-BF" : String).toList ∧ ¬ ("c43-r1-BF" : String).toList <+: p.toList

def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

def Q6ECodebookBF : Prop :=
  ∀ k : Nat, Stem (Tile.Construction.Prefix.EvenLabelData.labelAt k) ∨
      Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

end BF

namespace Gate

/-- `Tile.Construction.Family.GateFibre.G`, the target of `Tile.Construction.Family.GateFibre2`. -/
def G2 : String := "c43-r1-ret[D,gate]#side"

/-- `Tile.Construction.Family.GateFibre3.G`. -/
def G3 : String := "c43-r1-win-climb[in]#side"

def Sep (G : String) (p : String) : Prop :=
  p.toList ≠ [] ∧ ¬ p.toList <+: G.toList ∧ ¬ G.toList <+: p.toList

def Stem (G : String) (ℓ : String) : Prop := ∃ p rest, Sep G p ∧ ℓ = p ++ rest

def Q6ECodebookGate (G : String) : Prop :=
  ∀ k : Nat, Stem G (Tile.Construction.Prefix.EvenLabelData.labelAt k) ∨
      Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

end Gate

namespace Z

/-- `[ "SEED:", "c43-r1-DRP:", Tile.Construction.Family.SeedFrozenRoots.tdnLaunch,
Tile.Construction.Labels.DRPString.portLabel ]`, unfolded. -/
def zStems : List String :=
  ["SEED:", "c43-r1-DRP:", "c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]",
    "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]"]

def ZSep (p : String) : Prop :=
  ∀ q ∈ zStems, ¬ q.toList <+: p.toList ∧ ¬ p.toList <+: q.toList

def ZStem (ℓ : String) : Prop := ∃ p rest, ZSep p ∧ ℓ = p ++ rest

def Q6ECodebookZStem : Prop :=
  ∀ k : Nat, ZStem (Tile.Construction.Prefix.EvenLabelData.labelAt k) ∨
      Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

end Z

namespace Centre

def centreStem : String := "c43-r1-R5-centre-port["

def Q6ECodebookCentreFree : Prop :=
  ∀ k : Nat, (9 ≤ (Tile.Construction.Prefix.EvenLabelData.labelAt k).toList.length ∧
      (Tile.Construction.Prefix.EvenLabelData.labelAt k).toList.take 9 ≠ centreStem.toList.take 9) ∨
    Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

end Centre

namespace Edge

/-- `Tile.Construction.Family.EdgeFree.edgeStem`. -/
def edgeStem : String := "c43-r1-edge[R5-apex39,"

/-- `Tile.Construction.Family.EdgeFree.Z10BEdgeProof.Head`. -/
def Head (ℓ : String) : Prop :=
  ∃ k c, k < edgeStem.toList.length ∧ ℓ.toList[k]? = some c ∧
    some c ≠ edgeStem.toList[k]?

def Q6ECodebookEdgeFree : Prop :=
  ∀ k : Nat, Head (Tile.Construction.Prefix.EvenLabelData.labelAt k) ∨
      Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

abbrev edgeChars : List Char :=
  ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'R', '5', '-', 'a', 'p', 'e',
    'x', '3', '9', ',']

end Edge

end Tile.Construction.Prefix.Q6ECodebook



end

-- source: Tile.Construction.Prefix.ReaderSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.ReaderRoute

open Tile.Construction.Prefix.Transition (hasTail)

set_option backward.isDefEq.respectTransparency false in
inductive Edge where
  | lu | ln | pb | bl | en | branch | back
  deriving DecidableEq, Fintype

def sourceRole : Edge → Role
  | .lu => .lu | .ln => .ln | .pb => .pb | .bl => .bl
  | .en => .en | .branch => .branch | .back => .branchBack

def targetRole : Edge → Role
  | .lu => .ln | .ln => .pb | .pb => .bl | .bl => .en
  | .en => .branch | .branch => .branchBack | .back => .branchLow

def ordinal : Edge → Nat
  | .lu => 0 | .ln => 1 | .pb => 2 | .bl => 3
  | .en => 4 | .branch => 5 | .back => 6

def out (b : Bool) : Edge → Direction 3
  | .lu | .ln | .bl => xp | .pb => zm | .branch => xm
  | .en | .back => if b then yp else ym

def port (s : State) (b : Bool) : Edge → Label
  | .lu => lnPort s | .ln => pbPort s
  | .pb => inputLabel s .bl | .bl => inputLabel s .en
  | .en => inputLabel s (.branch b)
  | .branch => inputLabel s (.back b)
  | .back => inputLabel s (.low b)

/-- Driver blockers for the selected bit and either eventual station exit. -/
def initialOccupied (b final : Bool) : Finset (Position 3) :=
  {pos (-1) 1 0, if b then pos 2 0 0 else pos 2 2 0,
    if final then pos 31 1 1 else pos 31 2 0}

def roles : List Role := [.lu,.ln,.pb,.bl,.en,.branch,.branchBack,.branchLow]

def occupied (b final : Bool) (k : Edge) : Finset (Position 3) :=
  ((roles.take (ordinal k)).map (readerPos b)).foldl
    (fun acc p => insert p acc) (initialOccupied b final)

end Tile.Construction.Prefix.ReaderSchedule



end

-- source: Tile.Construction.Prefix.ProbeTailSpellReflectNorth
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSpellReflectNorth

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Family.OwnedSpellInjFields (nth)

/-- Constructor key of a north-port spelling: position 22 separates `base,` from `bridge,`;
positions 26, 27 and 31 read the port word. -/
def northKey (l : List Char) : Nat :=
  if nth l 22 = 'r' then 14
  else if nth l 26 = 'l' then (if nth l 27 = 'o' then 0 else 1)
  else if nth l 26 = 'b' then (if nth l 27 = 'i' then 2 else 4)
  else if nth l 26 = 'c' then 3
  else if nth l 26 = 'q' then 5
  else if nth l 26 = 'd' then 6
  else if nth l 26 = 's' then (if nth l 27 = 'a' then 7 else 8)
  else if nth l 26 = 'n' then 9
  else if nth l 26 = 'e' then (if nth l 31 = 'j' then 10 else 11)
  else if nth l 26 = 'o' then 12
  else 13

def northIdx : NorthPort → Nat
  | .lo _ _ _ => 0
  | .ln _ _ _ => 1
  | .bi _ _ => 2
  | .cp _ _ => 3
  | .branch _ _ _ => 4
  | .q _ _ _ => 5
  | .d _ _ _ => 6
  | .sa _ _ _ => 7
  | .store _ _ => 8
  | .northPath _ _ => 9
  | .evenJog _ _ => 10
  | .evenDrop _ _ => 11
  | .oddRepair _ _ => 12
  | .returnPath _ _ => 13
  | .bridge _ _ _ => 14

end Tile.Construction.Prefix.ProbeTailSpellReflectNorth



end

-- source: Tile.Construction.Prefix.StationSupport
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationSupport

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Guide

/-- At most two nonblank faces. -/
def TwoFace (t : PhysicalTile 3 Label) : Prop :=
  ∃ A B : Direction 3, ∀ e, t e ≠ none → e = A ∨ e = B

def readerA (b : Bool) : Role → Direction 3
  | .lu => zm | .ln => xm | .pb => xm | .bl => zp | .en => xm
  | .branch => if b then ym else yp
  | .branchBack => xp
  | .branchLow => if b then ym else yp

def readerB (b : Bool) : Role → Direction 3
  | .lu => xp | .ln => xp | .pb => zm | .bl => xp | .en => ym
  | .branch => xm
  | .branchBack => if b then yp else ym
  | .branchLow => xm

/-- The four store-role facts used by the patches. -/
structure StoreFacts (s : State) (b : Bool) (m : Position 3 × PhysicalTile 3 Label) : Prop where
  two : TwoFace m.2
  below : m.1 = pos (storeX true) (sourceStoreY (step s b).1 - 1) 2 → m.2 yp ≠ none
  at_ : m.1 = pos (storeX true) (sourceStoreY (step s b).1) 2 → m.2 ym ≠ none
  site : m.1 = pos 2 (sourceStoreY (step s b).1) 0 → m.2 xp ≠ none

end Tile.Construction.Prefix.StationSupport



end

-- source: Tile.Construction.Prefix.EvenReaderGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

/-- The original source input of a reader edge. -/
def readerInput (b : Bool) : Edge → Direction 3
  | .lu => zm
  | .ln | .pb | .en => xm
  | .bl => zp
  | .branch => if b then ym else yp
  | .back => xp

end Tile.Construction.Prefix.EvenReaderGeometry



end

-- source: Tile.Construction.Prefix.ProbeTailRoutePt
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

/-- The cell of a source point. -/
def cp (a : Pt) : Position 3 := pos a.1 a.2.1 a.2.2

/-- Two source points one unit step apart. -/
def UnitStep (a b : Pt) : Prop :=
  b = (a.1 + 1, a.2.1, a.2.2) ∨ b = (a.1 - 1, a.2.1, a.2.2) ∨
  b = (a.1, a.2.1 + 1, a.2.2) ∨ b = (a.1, a.2.1 - 1, a.2.2) ∨
  b = (a.1, a.2.1, a.2.2 + 1) ∨ b = (a.1, a.2.1, a.2.2 - 1)

instance (a b : Pt) : Decidable (UnitStep a b) := by
  unfold UnitStep
  infer_instance

end Tile.Construction.Prefix.ProbeTailRoutePt



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

/-- The coordinates of a numeric reset entry. -/
def resetEntryPt (e : Int × Int × Int × Nat) : Pt := (e.1, e.2.1, e.2.2.1)

/-- Translation along `x`. -/
def resetShift (d : Int) (q : Pt) : Pt := (q.1 + d, q.2.1, q.2.2)

/-- A coordinate box. -/
def ResetBox (x0 x1 y0 y1 z0 z1 : Int) (q : Pt) : Prop :=
  x0 ≤ q.1 ∧ q.1 ≤ x1 ∧ y0 ≤ q.2.1 ∧ q.2.1 ≤ y1 ∧ z0 ≤ q.2.2 ∧ q.2.2 ≤ z1

instance (x0 x1 y0 y1 z0 z1 : Int) (q : Pt) : Decidable (ResetBox x0 x1 y0 y1 z0 z1 q) := by
  unfold ResetBox
  infer_instance

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ForkKeySeparation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

def oldKey (s : Fin 4) (p : Bool) : PhysicalTile 3 String := oldFork (s + 2) p

def newKey (s : Fin 4) (p : Bool) : PhysicalTile 3 String := newFork (s + 2) s p

def faceSignature (t : PhysicalTile 3 String) :=
  (t Tile.Construction.Race.Race55Source.xm, t Tile.Construction.Race.Race55Source.xp,
      t Tile.Construction.Race.Race55Source.ym,
    t Tile.Construction.Race.Race55Source.yp, t Tile.Construction.Race.Race55Source.zm,
        t Tile.Construction.Race.Race55Source.zp)

theorem side_zero_unchanged (p : Bool) : newKey 0 p = oldKey 0 p := by
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> cases p <;> decide +kernel

theorem old_signature_injective (s t : Fin 4) (p q : Bool) :
    faceSignature (oldKey s p) = faceSignature (oldKey t q) → s = t ∧ p = q := by
  fin_cases s <;> fin_cases t <;> cases p <;> cases q <;> decide +kernel

theorem oldKey_injective (s t : Fin 4) (p q : Bool)
    (h : oldKey s p = oldKey t q) : s = t ∧ p = q :=
  old_signature_injective s t p q (congrArg faceSignature h)

/-- Exact physical deletion keys; side zero is deliberately excluded. -/
def Delete6 (t : PhysicalTile 3 String) : Prop :=
  ∃ (s : Fin 4) (p : Bool), s ≠ 0 ∧ t = oldKey s p

/-- `Delete6` is decidable (finite `Fin 4 × Bool` search, tile equality over six faces), so
`decide +kernel` can settle `¬ Delete6 t` for concrete tiles. -/
instance : DecidablePred Delete6 := fun t => by unfold Delete6; infer_instance

theorem delete6_oldKey_iff (s : Fin 4) (p : Bool) :
    Delete6 (oldKey s p) ↔ s ≠ 0 := by
  constructor
  · rintro ⟨t, q, ht, he⟩
    exact (oldKey_injective s t p q he).1.symm ▸ ht
  · intro hs
    exact ⟨s, p, hs, rfl⟩

/-- Frame two is retained. Terminal-source classification alone is not a
deletion criterion: the physical frame must also be different from two. -/
theorem delete6_oldFork_iff (j : Fin 4) (p : Bool) :
    Delete6 (oldFork j p) ↔ j ≠ 2 := by
  have hj : (j + 2 : Fin 4) + 2 = j := by fin_cases j <;> decide
  have hside : (j + 2 : Fin 4) ≠ 0 ↔ j ≠ 2 := by fin_cases j <;> decide
  have he : oldKey (j + 2) p = oldFork j p := by rw [oldKey, hj]
  rw [← he, delete6_oldKey_iff, hside]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Prefix.PolylineAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PolylineAdjacency

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment)

def ptPos (q : Pt) : Position 3 := pos q.1 q.2.1 q.2.2

def Link (q r : Pt) : Prop :=
  nbr (ptPos q) (toward q r) 0 = (ptPos r) 0 ∧
    nbr (ptPos q) (toward q r) 1 = (ptPos r) 1 ∧
    nbr (ptPos q) (toward q r) 2 = (ptPos r) 2 ∧
    toward r q = (toward q r).opposite

instance linkDecidable (q r : Pt) : Decidable (Link q r) := by
  unfold Link
  infer_instance

def Chain : List Pt → Prop
  | [] => True
  | [_] => True
  | q :: r :: rest => Link q r ∧ Chain (r :: rest)

open Tile.Construction.Prefix.PathGeometry (firstStep)

def GoodSegment (ab : Pt × Pt) : Prop :=
  (axisSegment ab.1 ab.2).head? = some (firstStep ab.1 ab.2) ∧
  Link ab.1 (firstStep ab.1 ab.2) ∧
  (axisSegment ab.1 ab.2).getLast? = some ab.2

instance goodSegmentDecidable (ab : Pt × Pt) : Decidable (GoodSegment ab) := by
  unfold GoodSegment
  infer_instance

def GoodSegments : List (Pt × Pt) → Prop
  | [] => True
  | [ab] => GoodSegment ab
  | ab :: cd :: rest =>
      GoodSegment ab ∧ ab.2 = cd.1 ∧ GoodSegments (cd :: rest)

instance goodSegmentsDecidable (segs : List (Pt × Pt)) : Decidable (GoodSegments segs) := by
  induction segs with
  | nil => exact isTrue trivial
  | cons ab tail ih =>
    cases tail with
    | nil =>
      change Decidable (GoodSegment ab)
      infer_instance
    | cons cd rest =>
      change Decidable (GoodSegment ab ∧ ab.2 = cd.1 ∧ GoodSegments (cd :: rest))
      letI := ih
      infer_instance

end Tile.Construction.Prefix.PolylineAdjacency



end

-- source: Tile.Construction.Prefix.ProbeTailWorkingResetGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailWorkingResetGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline axisSegment)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.PolylineAdjacency

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset (producer finalDirection)

/-- One outward neighbour beyond the last source role. -/
def exitPoint : ResetPhase → Pt
  | .tail => (0,8,5)
  | .lowerFirst | .lowerMiddle => (-2,8,5)
  | .west => (-32,8,5)
  | .head => (0,18,-2)

/-- A pre-producer waypoint makes half-open segment expansion start at the
actual producer. Every subsequent waypoint comes from the source route. -/
def corners : ResetPhase → List Pt
  | .tail => [(0,0,0),(0,1,0),(0,2,0),(0,2,5),(1,2,5),(1,8,5),(0,8,5)]
  | .lowerFirst => [(0,8,6),(0,8,5),(0,8,4),(0,9,4),(-1,9,4),(-1,9,9),
      (-1,18,9),(-1,18,1),(0,18,1),(1,18,1),(1,18,-1),(-1,18,-1),
      (-1,8,-1),(-1,8,5),(-2,8,5)]
  | .lowerMiddle => [(0,8,6),(0,8,5),(0,8,4),(0,9,4),(-1,9,4),(-1,9,9),
      (-1,19,9),(-1,19,0),(0,19,0),(0,19,-1),(-1,19,-1),(-1,8,-1),
      (-1,8,5),(-2,8,5)]
  | .west => [(0,8,5),(-1,8,5),(-31,8,5),(-32,8,5)]
  | .head => [(0,8,4),(0,8,5),(0,8,6),(-2,8,6),(-2,8,11),
      (-2,24,11),(-2,24,4),(-2,25,4),(0,25,4),(2,25,4),
      (2,25,-1),(0,25,-1),(0,18,-1),(0,18,-2)]

end Tile.Construction.Prefix.ProbeTailWorkingResetGeometry



end

-- source: Tile.Construction.Prefix.DoubleRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

/-- Keep only internal double-store edge labels, without decoding any wrapper. -/
def doubleKey : Label → Option (Bool × State × Bool × Fin 29)
  | .doubleEdge p s b i => some (p,s,b,i)
  | _ => none

/-- Every face avoids the internal double-store namespace. -/
def NoDoubleEdge (t : PhysicalTile 3 Label) : Prop :=
  ∀ d,(t d).bind doubleKey=none

/-- Source direction of an internal double edge, before any runtime indexing. -/
def edgeOut (s : State) (b : Bool) (i : Fin 29) : Direction 3 :=
  let y := sourceStoreY (step s b).1+1
  toward (doublePoint y ⟨i.val,by omega⟩) (doublePoint y ⟨i.val+1,by omega⟩)

end Tile.Construction.Prefix.DoubleRoute



end

-- source: Tile.Construction.Prefix.ChainRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ChainHeadRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The actual first tail role, with its bound supplied by the original
source-path length theorem rather than a new finite decision. -/
def headRole : Tile.Construction.Prefix.WorkingReset.ResetRole :=
  .inl ⟨.tail, ⟨0, by
    rw [Tile.Construction.Prefix.Stitch.reset_path_lengths]
    exact Nat.zero_lt_succ 12⟩⟩

end Tile.Construction.Prefix.Q6ChainHeadRepair

set_option autoImplicit false

namespace Tile.Construction.Prefix.ChainRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos yp zp)

open Tile.Construction.Prefix.Q6ChainHeadRepair

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

end

end Tile.Construction.Prefix.ChainRegistration



end

-- source: Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset (producer finalDirection)

open Tile.Construction.Prefix.PolylineAdjacency

open Tile.Construction.Prefix.ProbeTailWorkingResetGeometry

/-- Exact source input direction. -/
def incomingDir (p : ResetPhase) (i : Fin (points p).length) : Direction 3 :=
  toward ((points p)[i.val])
    (if h : i.val = 0 then producer p else (points p)[i.val-1]'(by omega))

/-- Exact source output direction, including the five final seams. -/
def outgoingDir (p : ResetPhase) (i : Fin (points p).length) : Direction 3 :=
  if h : i.val+1 < (points p).length then
    toward ((points p)[i.val]) ((points p)[i.val+1]'h)
  else finalDirection p

end Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections



end

-- source: Tile.Construction.Prefix.EvenStoreStart
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStoreStart

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative storeSite nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.Guide (guideTile guidePiece)

open Tile.Construction.Prefix.EvenStation (reader native evenSpell spellTile family doubleTile doublePiece detour detourTile detourPiece backwriteIn backwriteResume backwriteEdge)

open Tile.Construction.Prefix.Spelling (labelSpell)

/-- Current-state/read-bit projection of SA through its actual tail wrapper. -/
def saKey : Label → Option (State × Bool)
  | .north (.sa _ s b) => some (s,b)
  | .downDown l => saKey l
  | _ => none

def NoSA (t : PhysicalTile 3 Label) : Prop := ∀ e, (t e).bind saKey = none

def startPort (s : State) (b : Bool) : Label :=
  if hasTail s then .downDown (.north (.sa false s b)) else .north (.sa false s b)

def StoreOccurrence (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) : Prop :=
  ∃ a ∈ shiftedStorePiece false s b,
    (a.1,nativeStoreTile false s b a.1 a.2) = (q,t)

def rawFront (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  [(pos 0 (sourceStartY b) 0,startTile false s b),
   (pos 0 (sourceStartY b) 1,bridgeStartTile false s b),
   (pos 0 (sourceStartY b) 2,northCornerTile false s b)]

def rawRun (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange (northRunCount b (step s b).1)).map fun i =>
    (pos 0 (sourceStartY b + 1 + (i.val : Int)) 2,northRunTile false s b i)

def startCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  let raw := (pos 0 (sourceStartY b) 0,startTile false s b)
  let q := northShift (sourceStoreY (step s b).1) raw.1
  (q,nativeStoreTile false s b q (shiftedStoreTile false s b raw.1 raw.2))

/-- Actual even detour-edge grammar, at an arbitrary Nat index. -/
def evenEdgeChars (n : Nat) : List Char :=
  ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'e', ','] ++
    Tile.Construction.Family.OwnedSpellInjChars.natChars n ++ [']']

end Tile.Construction.Prefix.EvenStoreStart



end

-- source: Tile.Construction.Prefix.ReturnReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnInternal

/-- Source cell of the bridge, used only after an actual source occurrence or
a crossing witness has supplied membership. -/
def bridgeCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  ((returnBridge true s b).1,
    nativeReturnTile true s b (returnBridge true s b).1 (returnBridge true s b).2)

end Tile.Construction.Prefix.ReturnReceiver



end

-- source: Tile.Construction.Prefix.StockProbeLabels
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockProbeLabels

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.StockProbe (PState encP decP)

/-- Radix of a state field (`encP s < stateRadix`). -/
abbrev stateRadix : Nat := 10 * 63

/-- Radix of a natural-number edge field. -/
abbrev natRadix : Nat := 1024

def b2n (b : Bool) : Nat := if b then 1 else 0

def n2b (n : Nat) : Bool := n % 2 == 1

def encPS (p : Bool) (s : PState) : Nat := b2n p * stateRadix + encP s

def decPS (c : Nat) : Option (Bool × PState) :=
  (decP (c % stateRadix)).map fun s => (n2b (c / stateRadix), s)

def encTr (tr : Transition) : Nat :=
  ((encPS tr.parity tr.current * 2 + b2n tr.readBit) * 2 + b2n tr.writtenBit) * stateRadix +
    encP tr.next

def decTr (c : Nat) : Option Transition :=
  match decPS (c / stateRadix / 4), decP (c % stateRadix) with
  | some (p, s), some t => some ⟨p, s, n2b (c / stateRadix / 2), n2b (c / stateRadix), t⟩
  | _, _ => none

def fin2 (n : Nat) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

def encStoreEdge : StoreEdge → Nat
  | .saSa2 => 0 | .saSb => 1 | .sbSc => 2

def decStoreEdge (n : Nat) : StoreEdge :=
  if n % 3 = 0 then .saSa2 else if n % 3 = 1 then .saSb else .sbSc

/-- Tag (below 16) and payload of a north port. -/
def encNorth : NorthPort → Nat × Nat
  | .lo p s n => (0, encPS p s * natRadix + n % natRadix)
  | .ln p s e => (1, encPS p s * 2 + e.val)
  | .bi p s => (2, encPS p s)
  | .cp p s => (3, encPS p s)
  | .branch p s b => (4, encPS p s * 2 + b2n b)
  | .q p s b => (5, encPS p s * 2 + b2n b)
  | .d p s b => (6, encPS p s * 2 + b2n b)
  | .sa p s b => (7, encPS p s * 2 + b2n b)
  | .store tr e => (8, encTr tr * 3 + encStoreEdge e)
  | .northPath tr n => (9, encTr tr * natRadix + n % natRadix)
  | .evenJog tr e => (10, encTr tr * 2 + e.val)
  | .evenDrop tr e => (11, encTr tr * 2 + e.val)
  | .oddRepair tr n => (12, encTr tr * natRadix + n % natRadix)
  | .returnPath tr n => (13, encTr tr * natRadix + n % natRadix)
  | .bridge tr k o => (14, (encTr tr * 2 + k.val) * 2 + b2n o)

def decNorth (tag c : Nat) : Option NorthPort :=
  let ps (k : Nat) := decPS (c / k)
  match tag with
  | 0 => (ps natRadix).map fun (p, s) => .lo p s (c % natRadix)
  | 1 => (ps 2).map fun (p, s) => .ln p s (fin2 c)
  | 2 => (ps 1).map fun (p, s) => .bi p s
  | 3 => (ps 1).map fun (p, s) => .cp p s
  | 4 => (ps 2).map fun (p, s) => .branch p s (n2b c)
  | 5 => (ps 2).map fun (p, s) => .q p s (n2b c)
  | 6 => (ps 2).map fun (p, s) => .d p s (n2b c)
  | 7 => (ps 2).map fun (p, s) => .sa p s (n2b c)
  | 8 => (decTr (c / 3)).map fun tr => .store tr (decStoreEdge c)
  | 9 => (decTr (c / natRadix)).map fun tr => .northPath tr (c % natRadix)
  | 10 => (decTr (c / 2)).map fun tr => .evenJog tr (fin2 c)
  | 11 => (decTr (c / 2)).map fun tr => .evenDrop tr (fin2 c)
  | 12 => (decTr (c / natRadix)).map fun tr => .oddRepair tr (c % natRadix)
  | 13 => (decTr (c / natRadix)).map fun tr => .returnPath tr (c % natRadix)
  | 14 => (decTr (c / 4)).map fun tr => .bridge tr (fin2 (c / 2)) (n2b c)
  | _ => none

def encPort : GuidePort → Nat
  | .entrance => 0 | .edge i => i.val + 1 | .fork => 63

def decPort (n : Nat) : GuidePort :=
  if n = 0 then .entrance
  else if h : n - 1 < 62 then .edge ⟨n - 1, h⟩ else .fork

def encKey : ResetKey → Nat
  | .continueKey => 0 | .terminalKey => 1 | .dormant s => encP s + 2

def decKey (n : Nat) : Option ResetKey :=
  if n = 0 then some .continueKey else if n = 1 then some .terminalKey
  else (decP (n - 2)).map .dormant

/-- **Label code**: tag `< 32` plus `32 *` payload. -/
def enc : Label → Nat
  | .north port => (encNorth port).1 + 32 * (encNorth port).2
  | .guide p t port => 17 + 32 * (encPS p t * 64 + encPort port)
  | .resetStart p key => 18 + 32 * (encKey key * 2 + b2n p)

def dec (c : Nat) : Option Label :=
  let tag := c % 32
  let x := c / 32
  if tag < 15 then (decNorth tag x).map .north
  else if tag = 17 then (decPS (x / 64)).map fun (p, t) => .guide p t (decPort (x % 64))
  else if tag = 18 then (decKey (x / 2)).map fun k => .resetStart (n2b x) k
  else none

def smallN : NorthPort → Bool
  | .lo _ _ n => decide (n < natRadix)
  | .northPath _ n => decide (n < natRadix)
  | .oddRepair _ n => decide (n < natRadix)
  | .returnPath _ n => decide (n < natRadix)
  | _ => true

/-- The labels `dec` inverts. -/
def small : Label → Bool
  | .north p => smallN p
  | _ => true

end Tile.Construction.Prefix.StockProbeLabels



end


