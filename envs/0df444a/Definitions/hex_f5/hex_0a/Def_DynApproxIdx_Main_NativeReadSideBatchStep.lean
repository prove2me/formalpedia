-- Prove2me | Definitions.hex_f5.hex_0a.Def_DynApproxIdx_Main_NativeReadSideBatchStep
-- name    : DynApproxIdx_Main_NativeReadSideBatchStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:33:51.806705+00:00
-- url     : https://prove2.me/theorems/f50a8b86-f235-5b9e-be29-b6a5b8121a49
-- title:
--   Physical loop iteration for a query-side packet
-- statement:
--   For one compact packet, the physical loop loads the canonical identifier, obtains its journaled partition bit, writes that bit to the compression plane, advances the packet pointer by three, and jumps back to the loop entry. The cache and journal retain the same exact updates as one lookup.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Compact packet traversal for substring partition preparation.

import Definitions.hex_b9.hex_37.Def_DynApproxIdx_Main_NativeReadSideBatch

namespace DynApproxIdx.Main.NativeReadSideBatch
open DynBrooks RangeTree.RAM TemporarySideJournal NativeMaterializedQuerySide

def changedRegs : Finset ℕ := guardRegs ∪ lookupScratch ∪ {57}

def charge := 3+((route.emit.size+2)*7+10+(save.emit.size+2))+(advance.emit.size+2)+1

def StepSpec := ∀ (σ w N base cursor limit id top pc dst : ℕ) (p : Planes) (perm temp : NativeLazyParseSide.Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  0<w → 8*(route.degree+1)*Nat.clog 2 (σ+3) ≤ w → 8*(save.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  8*(advance.degree+1)*Nat.clog 2 (σ+3) ≤ w → base≤2^w →
  Layout (cap σ) N base p → id<N → base≤top → top+2<cap σ → 128 ≤ dst → dst+N≤cursor →
  cursor+3≤limit → limit≤p.persistentSide → 2*limit < 2^w →
  At P pc (NativeReadSideBatch.code pc) → c.pc=pc →
  (c.mem 40).toNat=p.persistentSide → (c.mem 41).toNat=p.persistentFlag →
  (c.mem 42).toNat=p.querySide → (c.mem 43).toNat=p.queryFlag →
  (c.mem 57).toNat=cursor → (c.mem 58).toNat=limit → (c.mem 59).toNat=dst → (c.mem 60).toNat=top →
  (c.mem cursor).toNat=id →
  NativeLazyParseSide.cached c.mem p.persistentSide p.persistentFlag N perm → NativeLazyParseSide.cached c.mem p.querySide p.queryFlag N temp →
  let a:=perm id;let t:=temp id;let prior:=a.or t
  let val:=NativeLazyParseSide.chosen prior (ω c.coinPos)
  let added:=extra p id a.isSome t.isSome
  ∃ k,k ≤ charge ∧ let d:=run P ω c k
    d.pc=pc ∧ (d.mem 57).toNat=cursor+3 ∧ d.mem (dst+id)=NativeLazyParseSide.word val ∧ d.coinPos=c.coinPos+NativeLazyParseSide.draws prior ∧
    NativeLazyParseSide.cached d.mem p.persistentSide p.persistentFlag N perm ∧
    NativeLazyParseSide.cached d.mem p.querySide p.queryFlag N (if a.isSome then temp else Function.update temp id (some val)) ∧
    (d.mem 60).toNat=top+added.length ∧ logAt top added (observe d).mem ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀j,128 ≤ j → j≠dst+id → (j<top ∨ top+added.length ≤ j) → j∉added → d.mem j=c.mem j) ∧
    (∀j,j<64 → j∉changedRegs → d.mem j=c.mem j) ∧
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,usedCells (run P ω c j)≤usedCells c+k+7
end DynApproxIdx.Main.NativeReadSideBatch


