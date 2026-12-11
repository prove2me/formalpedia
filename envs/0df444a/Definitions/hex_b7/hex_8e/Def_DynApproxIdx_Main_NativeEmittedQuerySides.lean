-- Prove2me | Definitions.hex_b7.hex_8e.Def_DynApproxIdx_Main_NativeEmittedQuerySides
-- name    : DynApproxIdx_Main_NativeEmittedQuerySides
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:01:01.534981+00:00
-- url     : https://prove2.me/theorems/b78eac6f-e0f1-54fe-a796-c0ee586bbc77
-- title:
--   Sample partition sides for a physical batch of newly emitted query symbols
-- statement:
--   The emitted name records become actual side packets. Permanent cached sides are reused, temporary missing sides are sampled, and the resulting work plane and journal agree with the chronological coin trace.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_21.hex_0a.Def_DynApproxIdx_Main_NativePermanentSidePackets
namespace DynApproxIdx.Main.NativeEmittedQuerySides
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides NativeReadSideBatch NativeSubstringPassInput
open NativePermanentSidePackets (prepare scanAt endAt code budget)

def Arg {w : ℕ} (σ N base src cursor work top : ℕ) (ids : List ℕ) (p : Planes) (perm cache : Cache) (c : Config w) :=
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
  cached c.mem p.persistentSide p.persistentFlag N perm ∧ cached c.mem p.querySide p.queryFlag N cache

def Spec := ∀ (σ w N base src cursor work top pc : ℕ) (ids : List ℕ) (p : Planes) (perm cache : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Arg σ N base src cursor work top ids p perm cache c → At P pc (NativePermanentSidePackets.code pc) → c.pc=pc →
  let trace:=visit p perm ω ids cache c.coinPos
  ∃ k,k ≤ budget ids.length ∧ let d:=run P ω c k
    d.pc=NativePermanentSidePackets.endAt pc ∧ d.coinPos=trace.coins ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
    cached d.mem p.persistentSide p.persistentFlag N perm ∧
    (∀i∈ids,∃b,(perm i).or (trace.cache i)=some b ∧ d.mem (work+i)=word b) ∧
    (d.mem 60).toNat=top+trace.log.length ∧ logAt top trace.log (observe d).mem ∧ d.input=c.input ∧ d.output=c.output ∧ d.mem 63=c.mem 63 ∧
    (∀i,128 ≤ i → (i < cursor ∨ cursor+3*ids.length ≤ i) → (∀j∈ids,i≠work+j) →
      (i < top ∨ top+trace.log.length ≤ i) → i∉trace.log → d.mem i=c.mem i) ∧
    (∀i < k,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ k,usedCells (run P ω c i) ≤ usedCells c+↑k+↑(7*ids.length)
end DynApproxIdx.Main.NativeEmittedQuerySides


