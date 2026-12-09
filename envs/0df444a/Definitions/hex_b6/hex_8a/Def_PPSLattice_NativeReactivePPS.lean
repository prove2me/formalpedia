-- Prove2me | Definitions.hex_b6.hex_8a.Def_PPSLattice_NativeReactivePPS
-- name    : PPSLattice_NativeReactivePPS
-- status  : Definition
-- author  : @studer
-- created : 2026-12-09T00:49:04.066289+00:00
-- url     : https://prove2.me/theorems/b68a2d43-6604-5355-9ae2-3b9019912e18
-- title:
--   Native one-step PPS implementation
-- statement:
--   An explicit finite-tape program implements the PPS adversary activation, query and terminal handling using supplied encryption, challenge key, and rejection programs.
-- source:
--   Constructive finite-tape realization of the adaptive PPS query loop in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_e8.hex_49.Def_PPSLattice_ReactiveTapePPS
import Definitions.hex_0a.hex_a8.Def_PPSLattice_decPMove
import Definitions.hex_91.hex_2f.Def_RestrictedDec_Adversary

set_option autoImplicit false
set_option maxHeartbeats 3000000
open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial
open scoped ENNReal BigOperators
namespace PPSLattice

/-- A two-output reactive step on a supplied fair-coin tape; the prefix and
both retained output fields use the exact published budget. -/
def reactiveStep (D : RestrictedDec.Adversary) (lam : ℕ) (state input tape : Str) : Str × Str :=
  let budget := D.p.eval lam
  let out := BeyondDS.untup (D.f (BeyondDS.tup [encNat lam,state,input,tape.take budget]))
  ((out.getD 0 []).take budget,(out.getD 1 []).take budget)

end PPSLattice
namespace PPSLattice.ReactiveTape

abbrev NativeEnc := (Str × ℕ × Str × Str) → Str
abbrev NativeKey := (Str × Str × Str) → Str
abbrev NativeReject := (Str × Str) → Bool

def nativeField (i : ℕ) (s : Str) : Str := (BeyondDS.untup s).getD i []
def nativeTag (b : Bool) (w : Str) : Bool :=
  decide (w.length = 2) && !(w.getD 0 false) && decide (w.getD 1 false = b)
def validNativeQuery (p : ℕ × ℕ × ℕ × Str × ℕ) : Bool :=
  decide (p.2.2.1 ∈ Finset.Icc 1 p.1 ∧ p.2.2.1 ≠ p.2.1 ∧ p.2.2.2.1.length = p.2.2.2.2)
def nativeSetBad (N : ℕ) (w : Str) : Bool := !(decide (1 ≤ decBin w) && decide (decBin w ≤ N))

def nativeSetMatches (istar : ℕ) (w : Str) : Bool := decide (decBin w = istar)

abbrev NativeSetInput := ℕ × ℕ × Bool × Str

def validNativeSet (p : NativeSetInput) : Bool :=
  let S := BeyondDS.untup p.2.2.2
  let inRange := (S.filter (nativeSetBad p.1)).isEmpty
  let chosen := !(S.filter (nativeSetMatches p.2.1)).isEmpty
  inRange && (if p.2.2.1 then !chosen else chosen)
def nativeContext (clock N istar payload aux context : Str) : Str :=
  BeyondDS.tup [clock,N,istar,payload,aux,context]

/-- One transition after the first adversary activation. The tape arguments
are independently sampled extra coins, terminal-activation coins, and a fair fallback. -/
abbrev NativeAfterInput := Str × ℕ × ℕ × Bool × Str × ℕ × (Str × Str) × Str × Str × Bool

def nativeAfter (A : RestrictedDec.Adversary) (sampleEnc : NativeEnc)
    (sampleKey : NativeKey) (reject : NativeReject)
    (p : NativeAfterInput) : Frame :=
  let clock := p.1
  let N := p.2.1
  let istar := p.2.2.1
  let payload := p.2.2.2.1
  let ctx := p.2.2.2.2.1
  let remaining := p.2.2.2.2.2.1
  let r := p.2.2.2.2.2.2.1
  let aux := p.2.2.2.2.2.2.2.1
  let last := p.2.2.2.2.2.2.2.2.1
  let fair := p.2.2.2.2.2.2.2.2.2
  let tag := nativeField 0 r.2
  let arg := nativeField 1 r.2
  let mu := nativeField 2 r.2
  if nativeTag false tag then
    let i := decBin arg
    if validNativeQuery (N,istar,i,mu,clock.length) then
      let ct := sampleEnc (ctx,i,mu,aux)
      if reject (ctx,ct) then (true,false,[]) else (false,false,ppsFrame remaining r.1 ct)
    else (false,false,ppsFrame remaining r.1 [])
  else if nativeTag true tag && validNativeSet (N,istar,payload,arg) && decide (0 < remaining) then
    let sk := sampleKey (ctx,arg,aux)
    let terminal := reactiveStep A clock.length r.1 sk last
    let endTag := nativeField 0 terminal.2
    if nativeTag false endTag || nativeTag true endTag then (true,fair,[])
    else (true,(nativeField 1 terminal.2).getD 0 false,[])
  else (true,fair,[])
/-- Stock reactive PPS program, with a finite tape layout shared by each kernel.
The context fields are unary security clock, binary population and challenge index,
one payload bit, unary extra-coin width, and opaque sampler context. -/
def nativeStep (A : RestrictedDec.Adversary) (sampleEnc : NativeEnc)
    (sampleKey : NativeKey) (reject : NativeReject) : Step := fun p =>
  let ctx := p.1
  let frame := p.2.1
  let tape := p.2.2
  let clock := nativeField 0 ctx
  let lam := clock.length
  let n := A.p.eval lam
  let auxWidth := (nativeField 4 ctx).length
  let N := decBin (nativeField 1 ctx)
  let istar := decBin (nativeField 2 ctx)
  let payload := (nativeField 3 ctx).getD 0 false
  let r := reactiveStep A lam (nativeField 1 frame) (nativeField 2 frame) tape
  nativeAfter A sampleEnc sampleKey reject
    (clock,N,istar,payload,nativeField 5 ctx,decBin (nativeField 0 frame)-1,r,
      (tape.drop n).take auxWidth,tape.drop (n+auxWidth),tape.getD (n+auxWidth+n) false)

end PPSLattice.ReactiveTape


