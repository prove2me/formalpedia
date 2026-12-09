-- Prove2me | Definitions.hex_50.hex_1e.Def_PPSLattice_PointAndPermuteNativeReplay
-- name    : PPSLattice_PointAndPermuteNativeReplay
-- status  : Definition
-- author  : @studer
-- created : 2026-12-09T02:52:14.041354+00:00
-- url     : https://prove2.me/theorems/501ecc55-c66f-526c-9fe1-c38eb131700d
-- title:
--   Native adaptive point-and-permute replay and batch oracle interface
-- statement:
--   The exact native Garbling replay, typed setup tape, batch oracle adapter, and collection budget.
-- source:
--   Adaptive point-and-permute garbling from a uniform pseudorandom-function family, used by the lattice-based broadcast encryption mission.

import Mathlib
import Definitions.hex_39.hex_2e.Def_PPSLattice_UniformPRF
import Definitions.hex_52.hex_95.Def_PPSLattice_PointAndPermuteIdealChallenge
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_91.hex_2f.Def_RestrictedDec_Adversary

section FILE_GarbClosedTopology

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace PPSLattice.FixedTopology

/-- The first expanded wire number at original gate index j. -/
def gateStart (base ell j : ℕ) : ℕ := base+j*(2*ell+j+2)

def gateOutput (base ell j : ℕ) : ℕ := gateStart base ell j+2*(ell+j+1)

end PPSLattice.FixedTopology

end FILE_GarbClosedTopology

section FILE_GarbSerialization

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def rowToFin : Row ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

def rows : List Row := List.ofFn rowToFin.symm

end PPSLattice.GarbRows

end FILE_GarbSerialization

section FILE_TimedLists

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

/-- A clock can be used to request at most a specified number of list indices. -/
def boundedRange (clock : Str) (n : ℕ) : List ℕ := (List.range clock.length).take n

/-- Use the first `n` positions of a clock to write at most `n` copies of a bit. -/
def boundedReplicate (clock : Str) (n : ℕ) (b : Bool) : Str := (clock.take n).map fun _ => b

end PPSLattice

end FILE_TimedLists

section FILE_NativeTreeEval

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace TwoKeyTree

def rawXor (x y : Str) : Str := (x.zip y).map (fun p => xor p.1 p.2)

end TwoKeyTree
end PPSLattice

end FILE_NativeTreeEval

section FILE_GarbInitialRuntime

set_option autoImplicit false
set_option maxHeartbeats 800000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.GarbRows

/-- Compute the selected seed from the register and attach its permuted color. The
unary parameter field provides the clock for generating the seed bits. -/
def nativeWire (nField raw : Str) (j : ℕ) (b : Bool) : Str :=
  let n := BeyondDS.decNat nField
  let base := (2*n+1)*j
  let start := base+(if b then n else 0)
  (boundedRange nField n).map (fun i => raw.getD (start+i) false) ++
    [xor b (raw.getD (base+2*n) false)]

end PPSLattice.GarbRows

end FILE_GarbInitialRuntime

section FILE_GarbNativeTopology

set_option autoImplicit false
set_option maxHeartbeats 800000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

/-- The compiler needs only four truth tables, so the native implementation stores a code. -/
abbrev GateCode := ℕ × ℕ × ℕ

def interpret (g : GateCode) : Gate :=
  ⟨g.1,g.2.1,fun a b =>
    if g.2.2 = 1 then a else if g.2.2 = 2 then b else if g.2.2 = 3 then !(a && b) else false⟩

def nativeSelect (base : ℕ) (ws : List ℕ) (out : ℕ) : List GateCode :=
  (0,0,0) :: ws.mapIdx (fun j w => (w,base+j,if out = j then 1 else 2))

def nativeBlock (base : ℕ) (ws : List ℕ) (g : ℕ × ℕ) (real : Bool) :
    List GateCode :=
  nativeSelect base ws g.1 ++ nativeSelect (base+ws.length+1) ws g.2 ++
    [(base+ws.length,base+ws.length+1+ws.length,if real then 3 else 0)]

def nativeSlots (clock : Str) (ell j : ℕ) : List ℕ :=
  boundedRange clock ell ++ (boundedRange clock j).map (gateOutput ell ell)

/-- Compile the gates and outputs by closed arithmetic wire indexing and nested maps.
The clock needs to cover only the gate budget and original input width. -/
def nativePlan (clock : Str) (ell s : ℕ) (gs : List (ℕ × ℕ)) (outs : List ℕ) :
    List GateCode × List ℕ :=
  let a := (boundedRange clock s).flatMap fun j =>
    nativeBlock (gateStart ell ell j) (nativeSlots clock ell j)
      (gs.getD j (0,0)) (decide (j < gs.length))
  let base := gateStart ell ell s
  let ws := nativeSlots clock ell s
  let b := (outs.mapIdx (fun j w => nativeSelect (base+j*(ws.length+1)) ws w)).flatten
  let co := (List.range outs.length).map (fun j => base+j*(ws.length+1)+ws.length)
  (a++b,co)

end PPSLattice.FixedTopology

end FILE_GarbNativeTopology

section FILE_GarbNativeRows

set_option autoImplicit false
set_option maxHeartbeats 900000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- An exact-width total bit-word slice, using a public clock and default-false reads. -/
def sliceWidth (clock data : Str) (off count : ℕ) : Str :=
  (boundedRange clock count).map fun i => data.getD (off+i) false

/-- One uniform polynomial-time machine can evaluate the PRF family at unary width,
on a padded key and an arbitrary address word. -/
def prfWord (F : PRFFamily) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let n := BeyondDS.decNat (fs.getD 0 [])
  let k := readLabel n (fs.getD 1 [])
  let q := fs.getD 2 []
  List.ofFn (F n k q)

def nativeAddress (nonce gate : Str) (r : Row) (port : Bool) : Str :=
  BeyondDS.tup [nonce, gate, [r.1,r.2,port]]

end PPSLattice.GarbRows

end FILE_GarbNativeRows

section FILE_GarbNativeRealRows

set_option autoImplicit false
set_option maxHeartbeats 900000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def nativeFullWire (nField raw internal : Str) (ell j : ℕ) (b : Bool) : Str :=
  if j < ell then nativeWire nField raw j b else nativeWire nField internal (j-ell) b

def nativeFlip (nField raw internal : Str) (ell j : ℕ) : Bool :=
  (nativeFullWire nField raw internal ell j false).getD (BeyondDS.decNat nField) false

abbrev RealContext := Str × Str × Str × ℕ × Str

end PPSLattice.GarbRows

end FILE_GarbNativeRealRows

section FILE_GarbCircRuntime

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic Polynomial

namespace PPSLattice.GarbRows

def nativeCircuit (w : Str) : List (ℕ × ℕ) × List ℕ :=
  let fs := BeyondDS.untup w
  let g := (BeyondDS.untup (fs.getD 0 [])).map (fun z =>
    let p := BeyondDS.untup z
    (BeyondDS.decNat (p.getD 0 []),BeyondDS.decNat (p.getD 1 [])))
  (g,(BeyondDS.untup (fs.getD 1 [])).map BeyondDS.decNat)

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

end PPSLattice.GarbRows

end FILE_GarbCircRuntime

section FILE_GarbNativeOracle

set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

/-- Read a previously queried response from the local oracle transcript. -/
def replayLookup (q : Str) (log : Memo) : Str :=
  ((log.filter (fun p => decide (p.1=q))).head?.getD ([],[])).2

/-- Context for a local circuit-row replay. At the one protected wire side,
read a prequeried oracle value and never evaluate the dummy key. -/
abbrev OracleContext := RealContext × ℕ × Bool × Memo

def nativeOraclePad (M : Str → Str) (p : OracleContext) (gate : Str)
    (r : Row) (port : Bool) (w : ℕ) (side : Bool) : Str :=
  let nField := p.1.1
  let q := nativeAddress p.1.2.2.2.2 gate r port
  if w=p.2.1 ∧ side=p.2.2.1 then
    sliceWidth (false::nField) (replayLookup q p.2.2.2) 0 (BeyondDS.decNat nField+1)
  else
    M (BeyondDS.tup [nField,nativeFullWire nField p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 w side,q])

end PPSLattice.GarbRows

end FILE_GarbNativeOracle

section FILE_GarbNativeMoves

set_option autoImplicit false
set_option maxHeartbeats 1700000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def canonicalUnary (w : Str) : Str := boundedReplicate w (BeyondDS.decNat w) true ++ [false]

def canonicalGate (w : Str) : Str :=
  let fs := BeyondDS.untup w
  BeyondDS.tup [canonicalUnary (fs.getD 0 []),canonicalUnary (fs.getD 1 [])]

/-- Reconstruct the exact circuit validation word directly from the input
fields, keeping every potential unary index bounded by its source word. -/
def canonicalCircuit (w : Str) : Str :=
  let fs := BeyondDS.untup w
  BeyondDS.tup [BeyondDS.tup ((BeyondDS.untup (fs.getD 0 [])).map canonicalGate),
    BeyondDS.tup ((BeyondDS.untup (fs.getD 1 [])).map canonicalUnary)]

def circuitAdmissible (w : Str) : Bool := decide (canonicalCircuit w=w)

def moveTag (w : Str) : ℕ :=
  if w=[false,false] then 0 else if w=[false,true] then 1 else if w=[true,false] then 2 else 3

end PPSLattice.GarbRows

end FILE_GarbNativeMoves

section FILE_GarbReactiveTape

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PPSLattice
namespace ReactiveTape

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

/-- A fixed step context, a unary state bound, and a unary number of fresh
coins allocated per step. -/
abbrev Config := Str × Str × Str

/-- Terminal flag, terminal response, current reactive frame. -/
abbrev Frame := Bool × Bool × Str

abbrev State := Config × Frame × Str
abbrev Step := (Str × Str × Str) → Frame

/-- Consume one disjoint block from the remaining tape. The frame cap is
only a runtime guard and can be discharged separately for a typed game. -/
def step (f : Step) (p : State × Bool) : State :=
  let s := p.1
  let block := s.2.2.take s.1.2.2.length
  let next := if s.2.1.1 then s.2.1 else f (s.1.1,s.2.1.2.2,block)
  (s.1,(next.1,next.2.1,next.2.2.take s.1.2.1.length),s.2.2.drop s.1.2.2.length)

/-- Evaluate at most one reactive step per unary fuel element and return a
fresh bit if the game reaches its fuel bound without a terminal reply. -/
def run (f : Step) (input : Str × State) : Bool :=
  let done := input.1.foldl (fun s b => step f (s,b)) input.2
  if done.2.1.1 then done.2.1.2.1 else done.2.2.headD false

end ReactiveTape
end PPSLattice

end FILE_GarbReactiveTape

section FILE_GarbLocalReplayStep

set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- Context fields are unary security, budget, size bound, input width,
guessed wire, and guessed side. A policy can read additional fixed fields. -/
abbrev ReplyRequest := Str × Str × Str × Str

structure ReplayReplies where
  input : ReplyRequest → Str
  aux : ReplyRequest → Str
  challenge : ReplyRequest → Bool × Str

def replayField (w : Str) (j : ℕ) : Str := (BeyondDS.untup w).getD j []

def replayFrame (phase index x st reply : Str) : Str :=
  BeyondDS.tup [phase,index,x,st,reply]

def roundMachine (machine : Str → Str) (ctx st input coins : Str) : Str :=
  let budget := BeyondDS.decNat (replayField ctx 1)
  machine (BeyondDS.tup [replayField ctx 0,st,input,coins.take budget])

def keepGoing (phase index x st reply : Str) : ReactiveTape.Frame :=
  (false,false,replayFrame phase (true::index) x st reply)

def finishNow (hit bit : Bool) : ReactiveTape.Frame :=
  (true,hit && bit,[])

def circuitOK (ctx code : Str) : Bool :=
  circuitAdmissible code && decide ((nativeCircuit code).1.length ≤ BeyondDS.decNat (replayField ctx 2))

/-- Run one move of the original adversary. An inactive-label guess that
misses stops the reduction. The verdict after a hit is the original verdict,
including the original fair fallback for malformed post-challenge moves. -/
def localReplayStep (machine : Str → Str) (R : ReplayReplies) : ReactiveTape.Step :=
  fun p =>
    let ctx := p.1
    let frame := p.2.1
    let coins := p.2.2
    let phaseWord := replayField frame 0
    let phase := BeyondDS.decNat phaseWord
    let index := replayField frame 1
    let x := replayField frame 2
    let budget := BeyondDS.decNat (replayField ctx 1)
    let out := roundMachine machine ctx (replayField frame 3) (replayField frame 4) coins
    let st := (replayField out 0).take budget
    let move := (replayField out 1).take budget
    let tag := moveTag (replayField move 0)
    let body := replayField move 1
    let call : ReplyRequest := (ctx,frame,coins,body)
    let hit := decide (phase=2)
    let fallback := (coins.drop budget).head?.getD false
    if budget ≤ BeyondDS.decNat index then finishNow hit fallback else
    if tag=0 then
      keepGoing phaseWord index x st (if circuitOK ctx body then R.aux call else [])
    else if tag=1 then
      let ell := BeyondDS.decNat (replayField ctx 3)
      let wire := BeyondDS.decNat (replayField ctx 4)
      let side := (replayField ctx 5).head?.getD false
      if phase=0 ∧ body.length=ell then
        if wire < ell ∧ body.getD wire false=side then finishNow false false
        else keepGoing (encNat 1) index body st (R.input call)
      else finishNow hit fallback
    else if tag=2 then
      if phase=1 ∧ circuitOK ctx body = true then
        let response := R.challenge call
        if response.1 then keepGoing (encNat 2) index x st response.2
        else finishNow false false
      else finishNow hit fallback
    else
      if phase=2 then finishNow true (body.head?.getD false)
      else finishNow false fallback

end PPSLattice.GarbRows

end FILE_GarbLocalReplayStep

section FILE_GarbNativeClear

set_option autoImplicit false
set_option maxHeartbeats 1300000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def clearStep (p : Str × FixedTopology.GateCode) : Str :=
  FixedTopology.step p.1 (FixedTopology.interpret p.2)

end PPSLattice.GarbRows

end FILE_GarbNativeClear

section FILE_GarbNativeOracleRows

set_option autoImplicit false
set_option maxHeartbeats 1800000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def nativeGateSide (p : RealContext) (w : ℕ) (color : Bool) : Bool :=
  xor color (nativeFlip p.1 p.2.1 p.2.2.1 p.2.2.2.1 w)

def nativeOracleRow (M : Str → Str) (p : OracleContext) (gate : Str)
    (out : ℕ) (g : FixedTopology.GateCode) (r : Row) : Str :=
  let a := nativeGateSide p.1 g.1 r.1
  let b := nativeGateSide p.1 g.2.1 r.2
  let o := (FixedTopology.interpret g).table a b
  let ko := nativeFullWire p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 out o
  TwoKeyTree.rawXor ko (TwoKeyTree.rawXor
    (nativeOraclePad M p gate r false g.1 a) (nativeOraclePad M p gate r true g.2.1 b))

end PPSLattice.GarbRows

end FILE_GarbNativeOracleRows

section FILE_GarbNativeTarget

set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def rowOfNumber (n : ℕ) : Row := (decide (2 ≤ n%4),decide (n%2=1))

/-- If the row is inactive, select its first inactive source port and
return that wire number and logical side. -/
def nativeTarget (p : RealContext) (clear : Str) (g : FixedTopology.GateCode) (r : Row) :
    Bool × Bool × ℕ × Bool :=
  let a := nativeGateSide p g.1 r.1
  let b := nativeGateSide p g.2.1 r.2
  if a = clear.getD g.1 false then
    (decide (b ≠ clear.getD g.2.1 false),true,g.2.1,b)
  else
    (true,false,g.1,a)

end PPSLattice.GarbRows

end FILE_GarbNativeTarget

section FILE_GarbNativeHybridRow

set_option autoImplicit false
set_option maxHeartbeats 2200000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

abbrev RenderContext := OracleContext × Str × Str × ℕ × Str

/-- One row of the actual replay, with a public cut. The explicit tape is
read only for an inactive prior cell. Other pads use the prequeried table
at the protected slot, and the ordinary family everywhere else. -/
def nativeHybridRow (M : Str → Str) (job : RenderContext) (i : ℕ)
    (g : FixedTopology.GateCode) (r : Row) : Str :=
  let ctx := job.1
  let nField := ctx.1.1
  let n := BeyondDS.decNat nField
  let clear := job.2.1
  let rowsTape := job.2.2.1
  let cut := job.2.2.2.1
  let clock := job.2.2.2.2
  let cell := cellNumber i r
  if cell < cut && (nativeTarget ctx.1 clear g r).1 then
    sliceWidth (false::nField) rowsTape ((n+1)*cell) (n+1)
  else
    nativeOracleRow M ctx (boundedReplicate clock i true ++ [false]) (ctx.1.2.2.2.1+i) g r

end PPSLattice.GarbRows

end FILE_GarbNativeHybridRow

section FILE_GarbNativeHybridBits

set_option autoImplicit false
set_option maxHeartbeats 3200000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def nativeHybridTableWord (M : Str → Str) (job : RenderContext) (i : ℕ)
    (g : FixedTopology.GateCode) : Str :=
  rows.flatMap (nativeHybridRow M job i g)

def nativeHybridPayload (M : Str → Str) (job : RenderContext)
    (gates : List FixedTopology.GateCode) : Str :=
  (gates.mapIdx (nativeHybridTableWord M job)).flatten

/-- Serialize every compiled row in cell order and append the original nonce
and output permutation bits. -/
def nativeHybridBits (M : Str → Str) (job : RenderContext)
    (gates : List FixedTopology.GateCode) (outs : List ℕ) : Str :=
  let p := job.1.1
  p.2.2.2.2 ++ nativeHybridPayload M job gates ++ outs.map (nativeFlip p.1 p.2.1 p.2.2.1 p.2.2.2.1)

end PPSLattice.GarbRows

end FILE_GarbNativeHybridBits

section FILE_GarbBatchReplayLaw

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity
open PPSLattice.GarbRows

namespace PPSLattice.UniformPRF

def emitQuery (q : Str) : Str := BeyondDS.tup [[false],q]
def emitFinish (b : Bool) : Str := BeyondDS.tup [[true],[b]]

end PPSLattice.UniformPRF

end FILE_GarbBatchReplayLaw

section FILE_GarbNativeBatch

set_option autoImplicit false
set_option maxHeartbeats 2700000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.UniformPRF

def memoWord (log : Memo) : Str :=
  BeyondDS.tup (log.map fun kv => BeyondDS.tup [kv.1,kv.2])

def decodeMemo (raw : Str) : Memo :=
  (BeyondDS.untup raw).map fun kv =>
    let fs := BeyondDS.untup kv
    (fs.getD 0 [],fs.getD 1 [])

def batchPack (ctx q : Str) (qs : List Str) (log : Memo) : Str :=
  BeyondDS.tup [ctx,q,BeyondDS.tup qs,memoWord log]

def batchContinue (finish : Str × Memo → Bool) (ctx : Str) (qs : List Str) (log : Memo) : Str :=
  if qs.isEmpty then BeyondDS.tup [[],emitFinish (finish (ctx,log))]
  else
    let q := qs.head?.getD []
    BeyondDS.tup [batchPack ctx q qs.tail log,emitQuery q]

def batchStep (prepare : Str × Str → Str × List Str) (finish : Str × Memo → Bool)
    (input : Str) : Str :=
  let fs := BeyondDS.untup input
  let saved := fs.getD 1 []
  if saved.isEmpty then
    let frame := prepare (fs.getD 0 [],fs.getD 3 [])
    batchContinue finish frame.1 frame.2 []
  else
    let fields := BeyondDS.untup saved
    let ctx := fields.getD 0 []
    let q := fields.getD 1 []
    let qs := BeyondDS.untup (fields.getD 2 [])
    let log := decodeMemo (fields.getD 3 [])
    batchContinue finish ctx qs ((q,fs.getD 2 [])::log)

end PPSLattice.UniformPRF

end FILE_GarbNativeBatch

section FILE_GarbLocalReplies

set_option autoImplicit false
set_option maxHeartbeats 6500000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

/-- The frame context extends the public bounds with the reserved nonces,
setup tape, challenge wire tape, fresh row tape, current cut, replacement
selector, oracle transcript, and a unary public work clock. -/
def requestNonce (p : ReplyRequest) : Str :=
  let pool := BeyondDS.untup (replayField p.1 6)
  let index := BeyondDS.decNat (replayField p.2.1 1)
  pool.getD index []

def requestPlan (p : ReplyRequest) : List FixedTopology.GateCode × List ℕ :=
  let C := nativeCircuit p.2.2.2
  FixedTopology.nativePlan (replayField p.1 13) (BeyondDS.decNat (replayField p.1 3))
    (BeyondDS.decNat (replayField p.1 2)) C.1 C.2

def requestBase (p : ReplyRequest) (challenge : Bool) : RealContext :=
  let budget := BeyondDS.decNat (replayField p.1 1)
  let wireTape := if challenge then replayField p.1 8 else p.2.2.1.drop (budget+1)
  (replayField p.1 0,replayField p.1 7,wireTape,BeyondDS.decNat (replayField p.1 3),requestNonce p)

def requestOracle (p : ReplyRequest) (challenge : Bool) : OracleContext :=
  let ctx := requestBase p challenge
  let guessed := BeyondDS.decNat (replayField p.1 4)
  let side := (replayField p.1 5).head?.getD false
  let slot := if challenge || decide (guessed < ctx.2.2.2.1) then guessed
    else ctx.2.2.2.1+(requestPlan p).1.length
  (ctx,slot,side,decodeMemo (replayField p.1 12))

def requestInputWord (p : ReplyRequest) : Str :=
  let nField := replayField p.1 0
  let sField := replayField p.1 2
  let ellField := replayField p.1 3
  let raw := replayField p.1 7
  let x := p.2.2.2
  let labels := (List.range x.length).map fun j => nativeWire nField raw j (x.getD j false)
  BeyondDS.tup [nField,ellField,sField,BeyondDS.tup labels]

def requestClear (p : ReplyRequest) (challenge : Bool) : Str :=
  let x := if challenge then replayField p.2.1 2
    else boundedReplicate (replayField p.1 13) (BeyondDS.decNat (replayField p.1 3)) false
  (requestPlan p).1.foldl (fun t g => clearStep (t,g)) x

def requestCut (p : ReplyRequest) : ℕ := decBin (replayField p.1 10)

def requestJob (p : ReplyRequest) (challenge : Bool) : RenderContext :=
  let cut := if challenge then
    if (replayField p.1 11).head?.getD false then requestCut p+1 else requestCut p
    else 0
  (requestOracle p challenge,requestClear p challenge,replayField p.1 9,cut,replayField p.1 13)

def renderRequest (M : Str → Str) (p : ReplyRequest) (challenge : Bool) : Str :=
  nativeHybridBits M (requestJob p challenge) (requestPlan p).1 (requestPlan p).2

def checkTarget (p : ReplyRequest) : Bool :=
  let gs := (requestPlan p).1
  let i := requestCut p / 4
  let g := gs.getD i (0,0,0)
  let r := rowOfNumber (requestCut p)
  let selected := nativeTarget (requestBase p true) (requestClear p true) g r
  let context := requestOracle p true
  decide (i<gs.length) && selected.1 &&
    decide (selected.2.2.1=context.2.1) && decide (selected.2.2.2=context.2.2.1)

def actualReplies (M : Str → Str) : ReplayReplies where
  input := requestInputWord
  aux := fun p => renderRequest M p false
  challenge := fun p => if checkTarget p then (true,renderRequest M p true) else (false,[])

end PPSLattice.GarbRows

end FILE_GarbLocalReplies

section FILE_GarbGameBudgets

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows
open BeyondDS

/-- One common cap for cells, independent of the chosen circuit and its choice
time. The experiment caps each emitted command by the same step budget. -/
def cellCap (budget : ℕ) : ℕ := 4*(budget*(4*budget+2)+(2*budget+1)*budget)

end PPSLattice.GarbRows

end FILE_GarbGameBudgets

section FILE_GarbNativeRequests

set_option autoImplicit false
set_option maxHeartbeats 1550000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def allRows : List Row := [(false,false),(false,true),(true,false),(true,true)]

def allPorts : List (Row × Bool) := allRows.product [false,true]

/-- Requests depend only on the independent nonce tape and a public gate cap,
so the uniform PRF oracle sees a fixed-size batch before the adaptive replay. -/
def batchRequests (clock : Str) (nonces : List Str) (gateCap : ℕ) : List Str :=
  (nonces.product ((boundedRange clock gateCap).product allPorts)).map fun a =>
    nativeAddress a.1 (boundedReplicate clock a.2.1 true ++ [false]) a.2.2.1 a.2.2.2

end PPSLattice.GarbRows

end FILE_GarbNativeRequests

section FILE_GarbNativeNonceReservoirLite

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

/-- Read the public number of fixed-width nonces from a finite tape. The
input-length clock bounds the list even for malformed binary counts. -/
def nonceWords (nField : Str) (count : ℕ) (raw : Str) : List Str :=
  let n := BeyondDS.decNat nField
  (boundedRange raw count).map fun i => (raw.drop (n*i)).take n

end PPSLattice.GarbRows

end FILE_GarbNativeNonceReservoirLite

section FILE_GarbNativeNonceGuard

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def comparePositions (q : List Str × ℕ × ℕ) : Bool :=
  decide (q.2.1=q.2.2) || !decide (q.1.getD q.2.1 [] = q.1.getD q.2.2 [])

/-- A collision guard for the actual list of native nonce words. -/
def wireNodup (xs : List Str) : Bool :=
  (List.range xs.length).all fun i => (List.range xs.length).all fun j => comparePositions (xs,i,j)

end PPSLattice.GarbRows

end FILE_GarbNativeNonceGuard

section FILE_GarbNativeAnnouncement

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def announceField (i : ℕ) (w : Str) : Str := (BeyondDS.untup w).getD i []

/-- The game's initial output is a state followed by its two unary public parameters. -/
def canonicalAnnouncement (r : Str × Str) : Str × Str × Str :=
  (r.1,canonicalUnary (announceField 0 r.2),canonicalUnary (announceField 1 r.2))

def firstAnnouncementStep (A : RestrictedDec.Adversary) (data : Str × Str) : Str × Str :=
  let cap := A.p.eval (BeyondDS.decNat data.1)
  let y := A.f (BeyondDS.tup [canonicalUnary data.1,[],BeyondDS.tup [],data.2.take cap])
  ((announceField 0 y).take cap,(announceField 1 y).take cap)

/-- Replay the adversary's initial public-parameter announcement from the
prefix of a larger fixed fair tape. -/
def prepareAnnouncement (A : RestrictedDec.Adversary) (data : Str × Str) : Str × Str × Str :=
  canonicalAnnouncement (firstAnnouncementStep A data)

end PPSLattice.GarbRows

end FILE_GarbNativeAnnouncement

section FILE_GarbReplayCandidate

set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

def straightReplay (machine prf : Str → Str) (p : Str × Memo) : Bool :=
  let fs := BeyondDS.untup p.1
  let ctx := BeyondDS.tup (fs.take 12 ++ [memoWord p.2] ++ fs.drop 13)
  let fuel := fs.getD 14 []
  let frame := fs.getD 15 []
  let coins := fs.getD 16 []
  let regular := fs.getD 17 []
  let clock := fs.getD 13 []
  let ready := (fs.getD 18 []).head?.getD false
  ready && ReactiveTape.run (localReplayStep machine (actualReplies prf))
    (fuel,((ctx,clock,regular),(false,false,frame),coins))

def tapeSlice (tape : Str) (start width : ℕ) : Str := (tape.drop start).take width

/-- Pre-sample the nonce pool, indexed-key placeholders, independent rows
and local tape before sending a nonadaptive batch of oracle queries. -/
def prepareReplay (A : RestrictedDec.Adversary) (fresh : Bool) (p : Str × Str) :
    Str × List Str :=
  let nField := p.1
  let n := BeyondDS.decNat nField
  let r := p.2
  let budget := A.p.eval n
  let pWord := boundedReplicate r budget true ++ [false]
  let gates := cellCap budget / 4
  let ce := (cellCap budget).size
  let we := (2*(budget+gates)).size
  let cutWord := tapeSlice r budget ce
  let wireWord := tapeSlice r (budget+ce) we
  let guess := decBin wireWord
  let side := decide (guess%2=1)
  let poolOffset := budget+ce+we
  let pool := nonceWords nField budget (tapeSlice r poolOffset (n*budget))
  let setupOffset := poolOffset+n*budget
  let setupTape := tapeSlice r setupOffset ((2*n+1)*budget)
  let keyOffset := setupOffset+(2*n+1)*budget
  let keyTape := tapeSlice r keyOffset ((2*n+1)*gates)
  let rowOffset := keyOffset+(2*n+1)*gates
  let rowTape := tapeSlice r rowOffset (4*(n+1)*gates)
  let localOffset := rowOffset+4*(n+1)*gates
  let block := budget+1+(2*n+1)*gates
  let localTape := tapeSlice r localOffset ((budget+1)*block)
  let b := budget+gates+2
  let clockLen := 64*(n+2)*b*b*b
  let clock := r.take clockLen
  let announcement := prepareAnnouncement A (nField,r)
  let sField := announcement.2.1
  let ellField := announcement.2.2
  let ready := decide (1 ≤ n) && decide (1 ≤ BeyondDS.decNat sField) &&
    decide (1 ≤ BeyondDS.decNat ellField) && wireNodup pool
  let initial := replayFrame (encNat 0) (encNat 0) [] announcement.1 nField
  let context := BeyondDS.tup [nField,pWord,sField,ellField,boundedReplicate r (guess/2) true ++ [false],
    [side],BeyondDS.tup pool,setupTape,keyTape,rowTape,cutWord,[fresh],[],clock,
    r.take (budget+1),initial,localTape,r.take block,[ready]]
  (context,if ready then batchRequests clock pool gates else [])

end PPSLattice.GarbRows

end FILE_GarbReplayCandidate

section FILE_GarbBatchAdversary

set_option autoImplicit false
set_option maxHeartbeats 1800000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.UniformPRF

def batchAdversary (prepare : Str × Str → Str × List Str) (finish : Str × Memo → Bool)
    (budget : Polynomial ℕ) : RestrictedDec.Adversary where
  f := batchStep prepare finish
  p := budget

end PPSLattice.UniformPRF

end FILE_GarbBatchAdversary

section FILE_GarbReplayCollectorTransitions

set_option autoImplicit false
set_option maxHeartbeats 3600000
open Polynomial QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

/-- A single public polynomial covers random tapes, oracle fuel and every
serialized collector message. -/
noncomputable def replayCollectionBudget (A : RestrictedDec.Adversary) : ℕ[X] :=
  let p := A.p
  let g := p*(4*p+2)+(2*p+1)*p
  let clock := 64*(X+2)*(p+g+2)^3
  let fields := clock+X+p+4*(p+g)+8+p*(2*X+2)+2*(X+p+3)+10
  let ctx := 38*fields+38
  let adr := 2*(X+g)+14
  let count := 8*p*g
  let word := 2*ctx+2*adr+2*(count*(2*adr+2))+2*(count*(4*adr+4*(X+1)+10))+8
  clock+count+1+word

end PPSLattice.GarbRows

end FILE_GarbReplayCollectorTransitions


