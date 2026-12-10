-- Prove2me | Definitions.hex_21.hex_0a.Def_DynApproxIdx_Main_NativePermanentSidePackets
-- name    : DynApproxIdx_Main_NativePermanentSidePackets
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:24:16.845466+00:00
-- url     : https://prove2.me/theorems/210addff-9da0-571e-b2b1-a62f8dd120dc
-- title:
--   Persistent random-side allocation for emitted edit parents
-- statement:
--   The physical sampler packs the IDs in chronological row order and extends the permanent partition cache. The coin cursor and all cache entries agree with the exact deferred-decision trace on every tape.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_18.hex_af.Def_DynApproxIdx_Main_NativeEmittedSidePackets

namespace DynApproxIdx.Main.NativePermanentSidePackets
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides NativeReadSideBatch NativeSubstringPassInput
open RangeTree.RAM.Expr (reg)

def setLimit := Cmd.set 58 (reg 35)
def prepare := Cmd.seq NativeEmittedSidePackets.program setLimit
def scanAt (pc : ℕ) := pc+prepare.emit.size
def endAt (pc : ℕ) := NativeReadSideBatch.endAt (scanAt pc)
def code (pc : ℕ) : Program := prepare.emit.code pc ++ NativeReadSideBatch.code (scanAt pc)
def emptyCache : Cache := fun _=>none

def budget (n : ℕ) := (prepare.emit.size+2)*(5*n+2)+charge*n+3

def Arg {w : ℕ} (σ N base src cursor work top : ℕ) (ids : List ℕ) (p : Planes) (cache : Cache) (c : Config w) :=
  let s:=observe c
  let lim:=cursor+3*ids.length
  0<w ∧ 8*(prepare.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧ 8*(route.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeMaterializedQuerySide.save.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeReadSideBatch.advance.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧ base ≤ 2^w ∧ Layout (cap σ) N base p ∧ (∀i∈ids,i<N) ∧
  base ≤ top ∧ top+2*ids.length < cap σ ∧ 128 ≤ work ∧ work+N ≤ cursor ∧ lim ≤ p.persistentSide ∧ 2*lim < 2^w ∧
  128 ≤ src ∧ 128 ≤ cursor ∧ src+6*ids.length < cap σ ∧ lim < cap σ ∧
  (src+6*ids.length ≤ cursor ∨ lim ≤ src) ∧
  s.mem 30=src ∧ s.mem 29=src+6*ids.length ∧ s.mem 35=cursor ∧ Handles s.mem src ids ∧
  s.mem 40=p.persistentSide ∧ s.mem 41=p.persistentFlag ∧ s.mem 42=p.querySide ∧ s.mem 43=p.queryFlag ∧
  s.mem 57=cursor ∧ s.mem 59=work ∧ s.mem 60=top ∧
  cached c.mem p.persistentSide p.persistentFlag N emptyCache ∧ cached c.mem p.querySide p.queryFlag N cache

def Spec := ∀ (σ w N base src cursor work top pc : ℕ) (ids : List ℕ) (p : Planes) (cache : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Arg σ N base src cursor work top ids p cache c → At P pc (code pc) → c.pc=pc →
  let trace:=visit p emptyCache ω ids cache c.coinPos
  ∃ k,k ≤ budget ids.length ∧ let d:=run P ω c k
    d.pc=endAt pc ∧ d.coinPos=trace.coins ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
    cached d.mem p.persistentSide p.persistentFlag N emptyCache ∧
    (∀i∈ids,∃b,trace.cache i=some b ∧ d.mem (work+i)=word b) ∧
    (d.mem 60).toNat=top+trace.log.length ∧ logAt top trace.log (observe d).mem ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → (i < cursor ∨ cursor+3*ids.length ≤ i) → (∀j∈ids,i≠work+j) →
      (i < top ∨ top+trace.log.length ≤ i) → i∉trace.log → d.mem i=c.mem i) ∧
    (∀i < k,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ k,usedCells (run P ω c i) ≤ usedCells c+↑k+↑(7*ids.length)
end DynApproxIdx.Main.NativePermanentSidePackets


