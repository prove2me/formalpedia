-- Prove2me | Definitions.hex_95.hex_b3.Def_PPSLattice_PointAndPermuteMarkedReplay
-- name    : PPSLattice_PointAndPermuteMarkedReplay
-- status  : Definition
-- author  : @studer
-- created : 2026-12-09T02:59:43.642082+00:00
-- url     : https://prove2.me/theorems/95b35efd-b539-5280-9ece-7f001c5dd1f4
-- title:
--   Marked cell replay and native PRF distinguisher
-- statement:
--   The source adaptive point-and-permute experiment with an indexed cell and protected wire side, and the corresponding explicit native PRF-oracle distinguisher.
-- source:
--   Adaptive point-and-permute garbling from a uniform pseudorandom-function family, used by the lattice-based broadcast encryption mission.

import Mathlib
import Definitions.hex_39.hex_2e.Def_PPSLattice_UniformPRF
import Definitions.hex_52.hex_95.Def_PPSLattice_PointAndPermuteIdealChallenge
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_50.hex_1e.Def_PPSLattice_PointAndPermuteNativeReplay
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_eb.hex_c4.Def_PPSLattice_circSize
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
import Definitions.hex_04.hex_89.Def_PPSLattice_decGMove
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_91.hex_2f.Def_RestrictedDec_Adversary
import Definitions.hex_89.hex_d7.Def_RestrictedDec_Circuit

section FILE_GarbHybridCells

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- One inactive row contains at least one pad keyed by the non-reachable
side of a well-scoped source wire. Select that port in the public order. -/
def hiddenPortAt {n : ℕ} (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (i : Fin gs.length) (r : Row) : Bool :=
  let prior := FixedTopology.run start (gs.take i.val)
  let g := gs[i]
  decide (xor r.1 (K g.left).flip = prior.getD g.left false)

end PPSLattice.GarbRows

end FILE_GarbHybridCells

section FILE_GarbHybridTape

set_option autoImplicit false
set_option maxHeartbeats 1800000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- The challenge is a deterministic bitstring given its internal wire keys
and the pre-drawn replacement row words. No random bits are consumed by the
clear topological evaluation. -/
def hybridTraceFromRows {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (cut : ℕ) : ℕ → Str → List FixedTopology.Gate →
      List (Table (n+1)) → List (Table (n+1))
  | _,_,[],_ => []
  | number,clear,g::gs,tables =>
    let left := wireLabel (K g.left) (clear.getD g.left false)
    let right := wireLabel (K g.right) (clear.getD g.right false)
    let random := tables.headD (fun _ _ => false)
    let current := fun r =>
      if cellNumber number r < cut ∧ r ≠ row left right then random r else
        realTable F nonce number (K g.left) (K g.right) (K clear.length) g.table r
    current :: hybridTraceFromRows F nonce K cut (number+1) (FixedTopology.step clear g) gs tables.tail

/-- Full exact challenge law conditional on a supplied nonce. The sampler
only needs the two public-width independent bit blocks. -/
noncomputable def tapeChallenge (F : PRFFamily) (n s ell : ℕ) (raw x nonce : Str)
    (C : RestrictedDec.Circuit) (cut : ℕ) : PMF Str :=
  let c := FixedTopology.compile ell s C
  (AvgPHETH.uniformDist ((2*n+1)*c.1.length)).bind fun keys =>
    (AvgPHETH.uniformDist (4*(n+1)*c.1.length)).map fun rows =>
      let K := fullKey n ell raw keys
      let tables := hybridTraceFromRows (F n) nonce K cut 0 x c.1 (readTables (n+1) c.1.length rows)
      nonce ++ tables.flatMap tableWord ++ realOutputMasks K c.2

end PPSLattice.GarbRows

end FILE_GarbHybridTape

section FILE_GarbNonceSupply

set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace PPSLattice.GarbRows

open scoped ENNReal

/-- Pre-draw the fair nonces for an upper bound on the number of responses.
Adaptive consumption of these entries does not change the sampling law. -/
noncomputable def nonceSupply (n : ℕ) : ℕ → PMF (List (Label n))
  | 0 => PMF.pure []
  | k+1 => (nonceSupply n k).bind fun tail =>
      (PMF.uniformOfFintype (Label n)).map (fun first => first::tail)

end PPSLattice.GarbRows

end FILE_GarbNonceSupply

section FILE_GarbNonceReplay

set_option autoImplicit false
set_option maxHeartbeats 3700000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open scoped ENNReal

/-- Execute a finite transcript state machine using a pre-drawn list of
nonces. The step may adapt arbitrarily to earlier outputs and nonces. -/
noncomputable def replayNonceTape {σ : Type} {n : ℕ} (step : σ → Label n → PMF σ) :
    List (Label n) → σ → PMF σ
  | [],st => PMF.pure st
  | q::qs,st => (step st q).bind (replayNonceTape step qs)

end PPSLattice.GarbRows

end FILE_GarbNonceReplay

section FILE_GarbNonceGame

set_option autoImplicit false
set_option maxHeartbeats 2900000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open scoped ENNReal

inductive TranscriptState
  | active (phase : ℕ) (x st input : Str)
  | guess (b : Bool)
  | fallback

noncomputable def readGuess : TranscriptState → PMF Bool
  | .guess b => PMF.pure b
  | _ => PMF.uniformOfFintype Bool

noncomputable def circuitWithNonce (F : PRFFamily) (n s ell : ℕ) (raw nonce : Str)
    (C : RestrictedDec.Circuit) : PMF Str :=
  (AvgPHETH.uniformDist ((2*n+1)*(FixedTopology.compile ell s C).1.length)).map fun tape =>
    realBits (F n) nonce (fullKey n ell raw tape) ell s C

noncomputable def nonceStep (F : PRFFamily) (A : RestrictedDec.Adversary) (n s ell : ℕ)
    (raw : Str) (cut : ℕ) (st : TranscriptState) (seed : Label n) : PMF TranscriptState :=
  let nonce := List.ofFn seed
  match st with
  | .guess b => PMF.pure (.guess b)
  | .fallback => PMF.pure .fallback
  | .active ph x st input =>
    (A.activate n st input).bind fun r =>
      match decGMove r.2 with
      | .query (some C) =>
        if circSize C ≤ s then
          (circuitWithNonce F n s ell raw nonce C).map (.active ph x r.1)
        else PMF.pure (.active ph x r.1 [])
      | .query none => PMF.pure (.active ph x r.1 [])
      | .input x' =>
        if ph=0 ∧ x'.length=ell then PMF.pure (.active 1 x' r.1 (inputBits n s ell raw x'))
        else PMF.pure .fallback
      | .circ (some C) =>
        if ph=1 ∧ circSize C ≤ s then
          (tapeChallenge F n s ell raw x nonce C cut).map (.active 2 x r.1)
        else PMF.pure .fallback
      | .circ none => PMF.pure .fallback
      | .guess b => PMF.pure (if ph=2 then .guess b else .fallback)

end PPSLattice.GarbRows

end FILE_GarbNonceGame

section FILE_GarbChallengeSplit

set_option autoImplicit false
set_option maxHeartbeats 2600000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

structure ChallengeStop (n : ℕ) where
  input : Str
  state : Str
  circuit : RestrictedDec.Circuit
  nonce : Label n
  remaining : List (Label n)

noncomputable def fallbackBefore (n : ℕ) : PMF (Bool ⊕ ChallengeStop n) :=
  (PMF.uniformOfFintype Bool).map Sum.inl

/-- Execute the original replay up to its chosen valid challenge.
Its output includes all information needed to continue the interaction. -/
noncomputable def beforeChallenge (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) :
    List (Label n) → ℕ → Str → Str → Str → PMF (Bool ⊕ ChallengeStop n)
  | [],_,_,_,_ => fallbackBefore n
  | nonce::tape,ph,x,st,input =>
    (A.activate n st input).bind fun r =>
      match decGMove r.2 with
      | .query (some C) =>
        if circSize C ≤ s then
          (circuitWithNonce F n s ell raw (List.ofFn nonce) C).bind
            (beforeChallenge F A n s ell raw tape ph x r.1)
        else beforeChallenge F A n s ell raw tape ph x r.1 []
      | .query none => beforeChallenge F A n s ell raw tape ph x r.1 []
      | .input x' =>
        if ph=0 ∧ x'.length=ell then
          beforeChallenge F A n s ell raw tape 1 x' r.1 (inputBits n s ell raw x')
        else fallbackBefore n
      | .circ (some C) =>
        if ph=1 ∧ circSize C ≤ s then PMF.pure (Sum.inr ⟨x,r.1,C,nonce,tape⟩)
        else fallbackBefore n
      | .circ none => fallbackBefore n
      | .guess b => if ph=2 then PMF.pure (Sum.inl b) else fallbackBefore n

end PPSLattice.GarbRows

end FILE_GarbChallengeSplit

section FILE_GarbMarkedCut

set_option autoImplicit false
set_option maxHeartbeats 1900000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- Return the hidden key for the one row changed at the current cut, if
there is such a row. Its choice reads only wire colours and clear values. -/
def electedKey {n : ℕ} (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate)
    (cut : ℕ) : Option (ℕ × Bool) :=
  if h : cut/4 < gs.length then
    let i : Fin gs.length := ⟨cut/4,h⟩
    let r := rowOfNumber cut
    if r ≠ activeRowAt K x gs i then some (portKeyAt K gs i r (hiddenPortAt K x gs i r))
    else none
  else none

end PPSLattice.GarbRows

end FILE_GarbMarkedCut

section FILE_GarbReplaySecurity

set_option autoImplicit false
set_option maxHeartbeats 3500000
open QAlgorithms.Complexity Polynomial

namespace PPSLattice.GarbRows

def cellBits (A : RestrictedDec.Adversary) (n : ℕ) : ℕ :=
  (cellCap (A.p.eval n)).size

def wireSideBits (A : RestrictedDec.Adversary) (n : ℕ) : ℕ :=
  (2*(A.p.eval n+cellCap (A.p.eval n)/4)).size

end PPSLattice.GarbRows

end FILE_GarbReplaySecurity

section FILE_GarbGuessAverage

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.GarbRows

open scoped ENNReal

/-- A selected slot is absent when the adjacent games make no change.
The test rejects if its independent guess misses the selected slot. -/
noncomputable def guessedSlot {d : ℕ}
    (p : PMF (Bool × Option (Fin (2^d)))) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2^d))).bind fun i =>
    p.map fun a => a.1 && decide (a.2 = some i)

end PPSLattice.GarbRows

end FILE_GarbGuessAverage

section FILE_GarbMarkedGame

set_option autoImplicit false
set_option maxHeartbeats 8000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def wireSideRank (w : ℕ × Bool) : ℕ := 2*w.1+w.2.toNat

/-- A cut's marked key retains its ordinary wire index and logical side. -/
def encodeMarkedSlot (bits : ℕ) (key : Option (ℕ × Bool)) : Option (Fin (2^bits)) :=
  key.bind fun w =>
    if h : wireSideRank w < 2^bits then some ⟨wireSideRank w,h⟩ else none

/-- The source hybrid annotated with the unique potential hidden-key guess.
The marker is drawn from the compiled clear computation and key colours. -/
noncomputable def finishMarked (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n s ell : ℕ) (raw : Str) (cut phaseCut bits : ℕ) :
    Bool ⊕ ChallengeStop n → PMF (Bool × Option (Fin (2^bits)))
  | .inl b => PMF.pure (b,none)
  | .inr c =>
    let gs := FixedTopology.compile ell s c.circuit
    (AvgPHETH.uniformDist ((2*n+1)*gs.1.length)).bind fun keys =>
      let K := fullKey n ell raw keys
      let mark := encodeMarkedSlot bits (electedKey K c.input gs.1 cut)
      (AvgPHETH.uniformDist (4*(n+1)*gs.1.length)).bind fun rand =>
        let rows := readTables (n+1) gs.1.length rand
        let tables := hybridTraceFromRows (F n) (List.ofFn c.nonce) K phaseCut 0 c.input gs.1 rows
        let ct := List.ofFn c.nonce ++ tables.flatMap tableWord ++ realOutputMasks K gs.2
        (((replayNonceTape (nonceStep F A n s ell raw 0) c.remaining (.active 2 c.input c.state ct)).bind
          readGuess)).map fun b => (b,mark)

noncomputable def guardedMarkedGame (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n cut phaseCut : ℕ) : PMF (Bool × Option (Fin (2^(wireSideBits A n)))) :=
  (A.activate n [] (BeyondDS.tup [])).bind fun r =>
    let fs := BeyondDS.untup r.2
    let s := BeyondDS.decNat (fs.getD 0 [])
    let ell := BeyondDS.decNat (fs.getD 1 [])
    if 1 ≤ s ∧ 1 ≤ ell then
      ((publicScheme F).setup n s ell).bind fun raw =>
        (nonceSupply n (A.p.eval n)).bind fun tape =>
          if tape.Nodup then
            (beforeChallenge F A n s ell raw tape 0 [] r.1 (encNat n)).bind
              (finishMarked F A n s ell raw cut phaseCut (wireSideBits A n))
          else PMF.pure (false,none)
    else (PMF.uniformOfFintype Bool).map (fun b => (b,none))

end PPSLattice.GarbRows

end FILE_GarbMarkedGame

section FILE_GarbReplayAssembly

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity
open scoped ENNReal

namespace PPSLattice.GarbRows

/-- The reference source experiment chooses the cut and a guessed protected
slot independently and accepts only on an exact match. -/
noncomputable def averagedMarkedGame (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n : ℕ) (fresh : Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2^(cellBits A n)))).bind fun i =>
    guessedSlot (guardedMarkedGame F A n i.val (i.val+fresh.toNat))

end PPSLattice.GarbRows

end FILE_GarbReplayAssembly

section FILE_GarbFinalReplayAssembly

open QAlgorithms.Complexity PPSLattice OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.GarbRows

open UniformPRF

noncomputable def replayDistinguisher (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) : RestrictedDec.Adversary :=
  batchAdversary (prepareReplay A fresh) (straightReplay A.f (prfWord F)) (replayCollectionBudget A)

end PPSLattice.GarbRows

end FILE_GarbFinalReplayAssembly


