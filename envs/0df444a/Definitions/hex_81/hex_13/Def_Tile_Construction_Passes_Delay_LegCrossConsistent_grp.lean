-- Prove2me | Definitions.hex_81.hex_13.Def_Tile_Construction_Passes_Delay_LegCrossConsistent_grp
-- name    : Tile_Construction_Passes_Delay_LegCrossConsistent_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:27:36.186922+00:00
-- url     : https://prove2.me/theorems/81131b10-be6e-51da-bb90-4a08ece3e0ac
-- title:
--   Passes.Delay.LegCrossConsistent and 2 more modules
-- statement:
--   Definition layer of 3 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Tdm.ShearBoundaryConsistent`, `Tile.Construction.Passes.Tdm.ShearedSameLegConsistent`, `Tile.Construction.Passes.Delay.LegCrossConsistent`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/ShearBoundaryConsistent.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/ShearedSameLegConsistent.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/LegCrossConsistent.lean

import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp

-- source: Tile.Construction.Passes.Tdm.ShearBoundaryConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ShearBoundaryConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion Engine StringMove)

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (up17)

/-- A position-only source projection. The station branch retains the
actual read bit and column; the route branch retains the emitted width. -/
def LowGeometry (w : WordVersion) (p : Bool) (q : Position 3) : Prop :=
  (∃ (c : Fin w.bits.length) (e : Ent),
    e ∈ Tile.Construction.Travel.J.entsT (Tile.Construction.Passes.Tdn.StructJ.par p) w.bits[c.val]
        w.bits[c.val] ∧
    Tile.Construction.Passes.Lift.Lift1J.P3 q = sx (32*(c.val:Int)) e.c) ∨
  Tile.Construction.Passes.Lift.Lift1J.P3 q ∈ trvCells (w.bits.length-1)

def TravelGeometry (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (q : Position 3) : Prop :=
  (∃ (c : Fin w.bits.length) (e : Ent),
    e ∈ Tile.Construction.Travel.J.entsT p w.bits[c.val]
      (Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
          w.bits[c.val]) ∧
    Tile.Construction.Passes.Lift.Lift1J.P3 q = sx (32*(c.val:Int)) e.c) ∨
  Tile.Construction.Passes.Lift.Lift1J.P3 q ∈ trvCells (w.bits.length-1)

/-- Inverse of the positive source shear, on the high band only. -/
def un7 (q : Pt) : Pt := (q.1,q.2.1,q.2.2-7)

def positiveTail : List Pt := Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
    Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf

def positiveSegment (first : Bool) : List Pt :=
  (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR
      first ++ Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
      Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf

def positiveHead : List Pt := Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
    Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf

end Tile.Construction.Passes.Tdm.ShearBoundaryConsistent



end

-- source: Tile.Construction.Passes.Tdm.ShearedSameLegConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ShearedSameLegConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent Parity)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (trvCells up17)

open Tile.Construction.Passes.Tdm.ShearBoundaryConsistent (un7)

def positiveTail : List Pt := Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
    Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf

def positiveSegment (first : Bool) : List Pt :=
  (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR
      first ++ Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
      Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf

def positiveHead : List Pt := Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
    Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece Engine StringMove NativeFrame RunContext bitRun)

def NativeGeometry (L : Nat) (p : Parity) (read write : Fin L → Bool) (q : Pt) : Prop :=
  (∃ (c : Fin L) (e : Ent), e ∈ Tile.Construction.Travel.J.entsT p (read c) (write c) ∧
    q=sx (32*(c.val:Int)) e.c) ∨ q ∈ trvCells (L-1)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr phi cK mk0)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt)

attribute [local irreducible] Tile.Construction.Travel.J.entsT
    Tile.Construction.Passes.Tdn.StructJ.entsN

def plus7 (q : Pt) : Pt := (q.1,q.2.1,q.2.2+7)

def NegativeKind (p : Bool) (kind : Tile.Construction.Passes.Out.OutgoingSource.RunKind) :
    Prop :=
  (∃ j mu,kind=.tdm j mu p) ∨ (∃ j,kind=.tdn j p)

end Tile.Construction.Passes.Tdm.ShearedSameLegConsistent



end

-- source: Tile.Construction.Passes.Delay.LegCrossConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.LegCrossConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control (Mode Parity DState DKey delta)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh segC headPiece)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun StringMove)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

open Tile.Construction.Passes.Delay.StructuralRouteContinuation (continuingPiece segmentPiece nextLaunch)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine NativeFrame RunContext RunKind)

open Tile.Construction.Passes.Lift.Lift1J (Ent Pt)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (up17)

def TravelGeometry (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (q : Position 3) : Prop :=
  (∃ (c : Fin w.bits.length) (e : Ent),
    e ∈ Tile.Construction.Travel.J.entsT p w.bits[c.val]
      (Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
          w.bits[c.val]) ∧
    Tile.Construction.Passes.Lift.Lift1J.P3 q=sx (32*(c.val:Int)) e.c) ∨
  Tile.Construction.Passes.Lift.Lift1J.P3 q ∈ trvCells (w.bits.length-1)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr cK mk0 wTrv)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Travel.RouteOK (modeAt)

def plus7 (q : Pt) : Pt := (q.1,q.2.1,q.2.2+7)

def TdmNativeGeometry (w : WordVersion) (p : Bool) (q : Pt) : Prop :=
  (∃ (c : Fin w.bits.length) (e : Ent),
    e ∈ Tile.Construction.Travel.J.entsT (Tile.Construction.Passes.Tdn.StructJ.par p) w.bits[c.val]
        w.bits[c.val] ∧
    q=sx (32*(c.val:Int)) e.c) ∨ q ∈ trvCells (w.bits.length-1)

end Tile.Construction.Passes.Delay.LegCrossConsistent



end


