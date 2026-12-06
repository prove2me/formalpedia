-- Prove2me | Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
-- name    : Tile_Construction_Arm_Trajectory_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:29:52.158544+00:00
-- url     : https://prove2.me/theorems/686fdbfd-c9e0-42c5-8aed-282d719b70de
-- title:
--   Arm.Trajectory and 6 more modules
-- statement:
--   Definition layer of 7 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Arm.Consistent`, `Tile.Construction.Arm.TightBox`, `Tile.Construction.Arm.Geometry`, `Tile.Construction.Arm.Passes`, `Tile.Construction.Arm.WholeArmConsistent`, `Tile.Construction.Arm.Serial`, `Tile.Construction.Arm.Trajectory`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/Consistent.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/TightBox.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/Geometry.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/Passes.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/WholeArmConsistent.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/Serial.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/Trajectory.lean

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_6c.hex_9b.Def_Tile_Construction_Transport_PieceBoxRoutes
import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp

-- source: Tile.Construction.Arm.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame)

/-- The exact two checked source envelopes, before placement. -/
def LocalBox (n : Nat) (seg : Seg) (u : Tile.Construction.Model.Scale.Pt) : Prop :=
  match seg with
  | .dly _ => Tile.Construction.Passes.Delay.Cube.dlyBoxR n u
  | _ => Tile.Construction.Chain.Footprint.stdBox n u

/-- Largest pass gap not already excluded by a single original local box. -/
def passGap : Seg → Nat | .dly _ => 2 | _ => 1

end Tile.Construction.Arm.Consistent



end

-- source: Tile.Construction.Arm.TightBox
section

set_option autoImplicit false

namespace Tile.Construction.Arm.TightBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece RunContext NativeFrame DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Delay.Cube (InBox)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Transport.PieceBoxRoutes (StdBox)

noncomputable section

/-- The LIFT pass box: the four piece boxes of `liftPass`. -/
def LiftB (L : ℤ) (u : Tile.Construction.Model.Scale.Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * L ∧
    ((-1 ≤ u.2.1 ∧ u.2.1 ≤ 20 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ 10) ∨
     (2 ≤ u.2.1 ∧ u.2.1 ≤ 8 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ 5) ∨
     (8 ≤ u.2.1 ∧ u.2.1 ≤ 19 ∧ -1 ≤ u.2.2 ∧ u.2.2 ≤ 16) ∨
     (8 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ 6 ≤ u.2.2 ∧ u.2.2 ≤ 18))

/-- The tight box of a segment kind, for words of length `L`. -/
def TightSeg (L : ℤ) : Seg → Tile.Construction.Model.Scale.Pt → Prop
  | .out => InBox (-3) (32 * L) (-1) 25 (-1) 11
  | .lift => LiftB L
  | .trv _ => InBox (-3) (32 * L) (-1) 25 (-8) 11
  | .tdm _ => InBox (-3) (32 * L) (-1) 25 (-8) 11
  | .tdn => StdBox L
  | .dly _ => InBox (-3) (32 * L + 20) (-15) 25 (-3) 11

section Pieces

open Tile.Construction.Passes.Out.BtermLiftJ (P cellsM headCell bodyM routeM)

section Tdn

open Tile.Construction.Passes.Tdn.RouteJ

end Tdn

end Pieces

end

end Tile.Construction.Arm.TightBox



end

-- source: Tile.Construction.Arm.Geometry
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Arm.Geometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Model.ServiceInstallLayout (destination exitSide)

open Tile.Construction.Passes.Out.OutgoingEnvelope

/-- The occurrence of move `j` of the piece `P` at frame `f`. -/
def mkOcc (P : SourcePiece) (f : NativeFrame) (hf : P.FrameCompatible f)
    (hw : P.context.word.bits ≠ []) (j : Fin (P.moves f.turn).length) : Occurrence where
  ref := .birth 0
  parent := .birth 0
  source := P
  frame := f
  frame_eq := hf
  nonemptyWord := hw
  index := j
  choice := if P.choiceReached j.val then some (.birth 0) else none
  choice_eq := by split <;> simp_all

section At

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {f : NativeFrame} {P : SourcePiece}

end At

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end Tile.Construction.Arm.Geometry



end

end

-- source: Tile.Construction.Arm.Passes
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Arm.Passes

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver OutExit OutColumn EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

open Tile.Construction.Passes.Out.OutgoingEnvelope

/-- An OUT exit as a generic CBP exit (start `1`, key `bterm`). -/
def toCbp {w : WordVersion} {side : Fin 4} {odd : Bool} (ex : OutExit w side odd) :
    CbpExit w side odd 1 := ⟨ex.column, ex.final, ex.trace, .bterm, ex.live⟩

/-- The OUT column trace of column `c` of an exit's word
(`Tile.Construction.Select.Tail.colTrace`). -/
def outTrace {w : WordVersion} {side : Fin 4} {odd : Bool} (ex : OutExit w side odd)
    (c : Fin w.bits.length) : OutColumn side odd w.bits c :=
  Tile.Construction.Select.Tail.colTrace (toCbp ex) c.val c.isLt

open Classical in
/-- OUT: the stations of every column (traces of one exit), the extra and BTERM. -/
def outPieces (w : WordVersion) (side : Fin 4) (odd : Bool) : List SourcePiece :=
  if h : Nonempty (OutExit w side odd) then
    (List.finRange w.bits.length).map (fun c =>
        SourcePiece.outStation w side odd c (outTrace (Classical.choice h) c)) ++
      [.outExtra w side odd (Classical.choice h), .bterm w side odd (Classical.choice h)]
  else []

open Classical in
/-- LIFT₁: one piece with its final route key. -/
def liftPieces (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity) :
    List SourcePiece :=
  if h : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Engine.finalState .lift1 w.bits) = some key then
    [.lift1 w p h.choose h.choose_spec]
  else []

open Classical in
/-- TRAVEL: the stations of every column and the live route. -/
def travelPieces (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) : List SourcePiece :=
  (List.finRange w.bits.length).map (SourcePiece.travelStation w p mode) ++
    if h : ∃ key, Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits) =
        some (.live key) then [.travelRoute w p mode h.choose h.choose_spec]
    else []

/-- The end of a DELAY generation: the idle route, or the deposit and, while continuing, its
tail. -/
def delayEnd (run : DelayRun) : List SourcePiece :=
  match h : run.key with
  | .idle ph => [.delayIdle run ph h]
  | .deposit ph b f fin =>
      .delayNew run ⟨ph, b, f, fin, h⟩ ::
        if hc : Tile.Construction.Passes.Delay.West.continuing run.key = true then
          [.delayTail run ⟨ph, b, f, fin, h⟩ hc]
        else []
  | .dormant => []

/-- DELAY: the stations of every column and the end of the generation. -/
def delayPieces (run : DelayRun) : List SourcePiece :=
  (List.finRange run.word.bits.length).map (SourcePiece.delayStation run) ++ delayEnd run

/-- **The pieces of one pass** of the run context `ctx`, in source order. -/
def passPieces : RunContext → List SourcePiece
  | ⟨w, .out side odd⟩ => outPieces w side odd
  | ⟨w, .lift1 p⟩ => liftPieces w p
  | ⟨w, .copy p pass mode⟩ => [.copy w p pass mode]
  | ⟨w, .travel p mode⟩ => travelPieces w p mode
  | ⟨_, .delay run⟩ => delayPieces run
  | ⟨w, .tdm pass mode p⟩ =>
      (List.finRange w.bits.length).map (SourcePiece.tdmStation w pass mode p) ++
        [.tdmRoute w pass mode p]
  | ⟨w, .tdn pass p⟩ =>
      (List.finRange w.bits.length).map (SourcePiece.tdnStation w pass p) ++ [.tdnRoute w pass p]

/-- The handoff target of the last piece of a pass. -/
def passNext (ctx : RunContext) (f : NativeFrame) : Option HandoffTarget :=
  (passPieces ctx).getLast?.bind fun P => P.handoff f

/-- **The handoff iteration**: the pieces of at most `k` passes, each at its frame. -/
def armFrom : ℕ → RunContext → NativeFrame → List (SourcePiece × NativeFrame)
  | 0, _, _ => []
  | k + 1, ctx, f => (passPieces ctx).map (fun P => (P, f)) ++
      match passNext ctx f with
      | some (.outgoing ctx' f') => armFrom k ctx' f'
      | _ => []

/-- A bound on the pass index of every leg (`i < passBound n` under `At`). -/
def passBound (n : ℕ) : ℕ :=
  13 + Tile.Construction.Passes.Delay.Transducer.phasePass
      (Tile.Construction.Model.Scale.wordLengthR5 n - 1) +
    (Tile.Construction.Seed.MacroSeedWord.seedCounters n).sum

/-- The number of passes the iteration is allowed. -/
def armFuel (n : ℕ) (bay : Fin 3) : ℕ := len bay * passBound n

/-- The OUT run context of the bay. -/
def outCtx (ρ : Root) (bay : Fin 3) (fork : EntryRef) : RunContext :=
  ⟨ρ.bayWord bay fork, .out ρ.side (!ρ.fanParity)⟩

/-- **The arm** of the root `ρ` toward `bay` (fork reference `fork`): OUT at the bay frame, then
the handoff iteration. -/
def arm (ρ : Root) (bay : Fin 3) (fork : EntryRef) : List (SourcePiece × NativeFrame) :=
  armFrom (armFuel ρ.content.n bay) (outCtx ρ bay fork) (ρ.bayFrame bay)

/-- The placed moves of the arm. -/
def armMoves (ρ : Root) (bay : Fin 3) (fork : EntryRef) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  (arm ρ bay fork).flatMap fun x => Tile.Construction.Intake.DeliveryMoves.placed x.2
      (x.1.moves x.2.turn)

/-- The successor index: the next pass of the leg, or pass `0` of the next leg. -/
def Adv (idx i idx' i' : ℕ) : Prop := (idx' = idx ∧ i' = i + 1) ∨ (idx' = idx + 1 ∧ i' = 0)

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

section Pass

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {f : NativeFrame}

/-- The OUT premise: an OUT context has an exit. -/
def OutLive (ctx : RunContext) : Prop :=
  ∀ side odd, ctx.kind = .out side odd → Nonempty (OutExit ctx.word side odd)

end Pass

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end Root

end Tile.Construction.Arm.Passes



end

end

-- source: Tile.Construction.Arm.WholeArmConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.WholeArmConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind NativeFrame SourcePiece StringMove DelayRun HandoffTarget WordVersion OutExit EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wLift0)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len tdnOff)

open Tile.Construction.Arm.Passes (passPieces passNext Adv liftPieces outPieces)

noncomputable section

abbrev passMoves (ctx : RunContext) (f : NativeFrame) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  (passPieces ctx).flatMap fun P =>
    Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)

abbrev passSites (ctx : RunContext) (f : NativeFrame) :
    List (Position 3) :=
  (passMoves ctx f).map Prod.fst

/-- Classification of the original finite leg indices, not a replacement
schedule and not a case split on passes, tiles, words or generations. -/
inductive AdjacentInterface (bay : Fin 3) (idx : Nat) : Prop where
  | out_lift (hidx : idx = 0) :
      AdjacentInterface bay idx
  | lift_travel (hidx : idx = 1) :
      AdjacentInterface bay idx
  | travel_travel (stage : Nat)
      (h0 : segAt bay idx = .trv stage)
      (h1 : segAt bay (idx+1) = .trv (stage+1)) :
      AdjacentInterface bay idx
  | travel_delay (stage : Nat)
      (h0 : segAt bay idx = .trv stage)
      (h1 : segAt bay (idx+1) = .dly (stage+1)) :
      AdjacentInterface bay idx
  | travel_tdm (hbay : bay = (2 : Fin 3)) (hidx : idx = 4) :
      AdjacentInterface bay idx
  | tdm_delay (stage : Nat)
      (h0 : segAt bay idx = .tdm stage)
      (h1 : segAt bay (idx+1) = .dly stage) :
      AdjacentInterface bay idx
  | delay_travel (stage : Nat)
      (h0 : segAt bay idx = .dly stage)
      (h1 : segAt bay (idx+1) = .trv stage) :
      AdjacentInterface bay idx
  | travel_tdn (stage : Nat)
      (h0 : segAt bay idx = .trv stage)
      (h1 : segAt bay (idx+1) = .tdn) :
      AdjacentInterface bay idx

open Tile.Blocks

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha}
  {x : Position 2} {u : TileType 2 (GluePort code.Label)}

end

end Tile.Construction.Arm.WholeArmConsistent



end

-- source: Tile.Construction.Arm.Serial
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Serial

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion NativeFrame RunContext RunKind SourcePiece HandoffTarget Engine)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Passes.Fup.Links (Seam)

open Tile.Construction.Intake.DeliveryLinks (Serial)

noncomputable section

def block (ctx : RunContext) (f : NativeFrame) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  (Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P => placed f (P.moves f.turn)

def whole (k : Nat) (ctx : RunContext) (f : NativeFrame) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  (Tile.Construction.Arm.Passes.armFrom k ctx f).flatMap fun x => placed x.2 (x.1.moves x.2.turn)

end

end Tile.Construction.Arm.Serial



end

-- source: Tile.Construction.Arm.Trajectory
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Trajectory

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Arm.Passes

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

noncomputable section

abbrev Pass := RunContext × NativeFrame

/-- Only the original outgoing passNext branch continues the original arm. -/
def next (v : Pass) : Option Pass :=
  match passNext v.1 v.2 with
  | some (.outgoing ctx f) => some (ctx,f)
  | _ => none

def atPass : Nat → Pass → Option Pass
  | 0, v => some v
  | t+1, v => (next v).bind (atPass t)

def passes : Nat → Pass → List Pass
  | 0, _ => []
  | k+1, v => v :: ((next v).toList.flatMap (passes k))

/-- Actual pass-index advancement along a fixed number of original handoffs. -/
inductive Advances : Nat → Nat → Nat → Nat → Nat → Prop
  | zero (idx i) : Advances 0 idx i idx i
  | step {t idx i mid j last l} : Adv idx i mid j →
      Advances t mid j last l → Advances (t+1) idx i last l

/-- Explicit actual-context provenance needed by the zero/one/two-gap geometry. -/
def ShortPair (idx i idx' j : Nat) (v w : Pass) : Prop :=
  (idx' = idx → j=i → v=w) ∧
  (idx' = idx → j=i+1 → next v=some w) ∧
  (idx' = idx → j=i+2 → ∃ mid, next v=some mid ∧ next mid=some w)

/-- One coherent ordering of the actual piece pair along the original recursion. -/
def OrderedPair (n : Nat) (root : Root) (bay : Fin 3) (s : Nat)
    (P : SourcePiece) (f : NativeFrame) (Q : SourcePiece) (g : NativeFrame) : Prop :=
  ∃ idx i idx' j ctx ctx',
    P ∈ passPieces ctx ∧ Q ∈ passPieces ctx' ∧
    At n root bay s idx i ctx f ∧ At n root bay s idx' j ctx' g ∧
    P.context=ctx ∧ Q.context=ctx' ∧ idx ≤ idx' ∧ (idx' = idx → i ≤ j) ∧
    ShortPair idx i idx' j (ctx,f) (ctx',g)

end

end Tile.Construction.Arm.Trajectory



end


