-- Prove2me | Definitions.hex_7c.hex_a8.Def_DynApproxIdx_Main_NativeMaterializedQuerySide
-- name    : DynApproxIdx_Main_NativeMaterializedQuerySide
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T15:16:55.076045+00:00
-- url     : https://prove2.me/theorems/7ca8bac2-0be3-54c3-a907-fdebe391d3a4
-- title:
--   Materialization of one journaled parse partition bit
-- statement:
--   A journaled side lookup followed by a single store puts the selected bit at the canonical identifier in a disjoint side plane. The result retains the same persistent cache, exact transient journal updates, and exact number of consumed coin words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Preparation of partition planes for substring and pattern compression.

import Definitions.hex_f8.hex_84.Def_DynApproxIdx_Main_StableTemporarySideJournal

namespace DynApproxIdx.Main.NativeMaterializedQuerySide
open DynBrooks RangeTree.RAM TemporarySideJournal
open RangeTree.RAM.Expr (reg)

def save := Cmd.store (reg 59+reg 55) (reg 56)
def lookupEnd (pc : ℕ) := pc+route.emit.size+12
def code (pc : ℕ) : Program := lookupCode pc ++ save.emit.code (lookupEnd pc)

def Spec :=
  ∀ (σ w N base id top pc dst : ℕ) (p : Planes) (perm temp : NativeLazyParseSide.Cache) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
    0<w → 8*(route.degree+1)*Nat.clog 2 (σ+3) ≤ w → 8*(save.degree+1)*Nat.clog 2 (σ+3) ≤ w → base≤2^w →
    Layout (cap σ) N base p → id<N → base≤top → top+2<cap σ → 128 ≤ dst → dst+N≤p.persistentSide →
    At P pc (code pc) → c.pc=pc → inputs p id top (observe c).mem → (c.mem 59).toNat=dst →
    NativeLazyParseSide.cached c.mem p.persistentSide p.persistentFlag N perm → NativeLazyParseSide.cached c.mem p.querySide p.queryFlag N temp →
    let a:=perm id;let t:=temp id;let prior:=a.or t
    let val:=NativeLazyParseSide.chosen prior (ω c.coinPos)
    let added:=extra p id a.isSome t.isSome
    ∃ k,k ≤ (route.emit.size+2)*7+10+(save.emit.size+2) ∧ let d:=run P ω c k
      d.pc=lookupEnd pc+save.emit.size ∧ d.mem (dst+id)=NativeLazyParseSide.word val ∧ d.coinPos=c.coinPos+NativeLazyParseSide.draws prior ∧
      NativeLazyParseSide.cached d.mem p.persistentSide p.persistentFlag N perm ∧
      NativeLazyParseSide.cached d.mem p.querySide p.queryFlag N (if a.isSome then temp else Function.update temp id (some val)) ∧
      (d.mem 60).toNat=top+added.length ∧ logAt top added (observe d).mem ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀ j,128 ≤ j → j≠dst+id → (j<top ∨ top+added.length ≤ j) → j∉added → d.mem j=c.mem j) ∧
      (∀ j,j<64 → j∉lookupScratch → d.mem j=c.mem j) ∧
      (∀ j<k,¬IsCompleted P (run P ω c j)) ∧ ∀ j ≤ k,usedCells (run P ω c j) ≤ usedCells c+k+7
end DynApproxIdx.Main.NativeMaterializedQuerySide


