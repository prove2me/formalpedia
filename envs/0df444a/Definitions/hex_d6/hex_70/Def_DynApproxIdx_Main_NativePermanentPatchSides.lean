-- Prove2me | Definitions.hex_d6.hex_70.Def_DynApproxIdx_Main_NativePermanentPatchSides
-- name    : DynApproxIdx_Main_NativePermanentPatchSides
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:28:34.827588+00:00
-- url     : https://prove2.me/theorems/d6704649-1481-59a5-b88d-8e44324ec1da
-- title:
--   Physical permanent sampling from a published patch slab
-- statement:
--   The linked word RAM reads a published descriptor window, packs its identifiers and samples the associated permanent partition. The exact cache, coin cursor and all preexisting external memory follow the chronological trace.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_36.hex_dc.Def_DynApproxIdx_Main_NativePermanentSideArguments

namespace DynApproxIdx.Main.NativePermanentPatchSides
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides NativeReadSideBatch NativeSubstringPassInput
open NativePermanentSideArguments NativePatchWindowLoad

def scanAt (pc : ℕ) (which : Window) := pc+(NativePermanentSideArguments.program which).emit.size
def endAt (pc : ℕ) (which : Window) := NativePermanentSidePackets.endAt (scanAt pc which)
def code (pc : ℕ) (which : Window) : Program := (NativePermanentSideArguments.program which).emit.code pc ++ NativePermanentSidePackets.code (scanAt pc which)
def budget (which : Window) (n : ℕ) := ((NativePermanentSideArguments.program which).emit.size+2)*10+NativePermanentSidePackets.budget n

def Ready {w : ℕ} (σ N base U src : ℕ) (which : Window) (ids : List ℕ) (W : Workspace) (cache : Cache) (c : Config w) :=
  let s:=observe c
  let lim:=W.packets+3*ids.length
  let p:=W.planes
  159 < cap σ ∧ 128 ≤ base ∧ layoutAddress base U+7 < cap σ ∧
  s.mem NativeAdvanceEditPatchHeader.patchBase=base ∧ s.mem (FixedScaleController.header+7)=U ∧
  s.mem (startField which)=src ∧ s.mem (startField which+1)=ids.length ∧
  NativeNumericFormation.wordsAt s.mem (layoutAddress base U) W.words ∧ (∀i∈W.words,i < cap σ) ∧
  (∀i∈ids,i<N) ∧ Handles s.mem src ids ∧
  0<w ∧ 8*((NativePermanentSideArguments.program which).degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativePermanentSidePackets.prepare.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧ 8*(route.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeMaterializedQuerySide.save.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeReadSideBatch.advance.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧ base ≤ 2^w ∧ Layout (cap σ) N base p ∧
  base ≤ W.journal ∧ W.journal+2*ids.length < cap σ ∧ 128 ≤ W.work ∧ W.work+N ≤ W.packets ∧ lim ≤ p.persistentSide ∧ 2*lim < 2^w ∧
  128 ≤ src ∧ 128 ≤ W.packets ∧ src+6*ids.length < cap σ ∧ lim < cap σ ∧
  (src+6*ids.length ≤ W.packets ∨ lim ≤ src) ∧
  cached c.mem p.persistentSide p.persistentFlag N NativePermanentSidePackets.emptyCache ∧ cached c.mem p.querySide p.queryFlag N cache

def Spec := ∀ (σ w N base U src pc : ℕ) (which : Window) (ids : List ℕ) (W : Workspace) (cache : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Ready σ N base U src which ids W cache c → At P pc (code pc which) → c.pc=pc →
  let p:=W.planes
  let trace:=visit p NativePermanentSidePackets.emptyCache ω ids cache c.coinPos
  ∃ k,k ≤ budget which ids.length ∧ let d:=run P ω c k
    d.pc=endAt pc which ∧ d.coinPos=trace.coins ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
    cached d.mem p.persistentSide p.persistentFlag N NativePermanentSidePackets.emptyCache ∧
    (∀i∈ids,∃b,trace.cache i=some b ∧ d.mem (W.work+i)=word b) ∧
    (d.mem 60).toNat=W.journal+trace.log.length ∧ logAt W.journal trace.log (observe d).mem ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → (i < W.packets ∨ W.packets+3*ids.length ≤ i) → (∀j∈ids,i≠W.work+j) →
      (i < W.journal ∨ W.journal+trace.log.length ≤ i) → i∉trace.log → d.mem i=c.mem i) ∧
    (∀i < k,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ k,usedCells (run P ω c i) ≤ usedCells c+↑k+↑(7*ids.length)
end DynApproxIdx.Main.NativePermanentPatchSides


