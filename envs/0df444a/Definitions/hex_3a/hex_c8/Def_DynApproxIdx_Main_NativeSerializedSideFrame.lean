-- Prove2me | Definitions.hex_3a.hex_c8.Def_DynApproxIdx_Main_NativeSerializedSideFrame
-- name    : DynApproxIdx_Main_NativeSerializedSideFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:46:03.470357+00:00
-- url     : https://prove2.me/theorems/3ac8c1a1-269c-5523-be2e-9cb972e98e7b
-- title:
--   Preserve the fringe invocation read spans during side preparation
-- statement:
--   The partition preparation from a serialized arm additionally preserves every high word outside its compact records, selected side cells, and exact journal, and every low register outside its stated scratch set.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Journaled random partition preparation for two-fringe substring recompression.

import Definitions.hex_12.hex_62.Def_DynApproxIdx_Main_NativePrepareSerializedSidePlan

namespace DynApproxIdx.Main.NativePrepareSerializedSidePlan
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringPassInput NativeOrderedLookup SignatureArena
open NativeReadyPartitionInvocation

def lowScratch := NativePartitionArmArguments.changed ∪ NativePreparePartitionPlane.regs

def FrameSpec := ∀ (σ w N base topLog pc : ℕ) (a : Invocation) (p : Planes) (perm temp : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  let g:=a.job.plan
  let v:=visit p perm ω (g.items.map Prod.fst) temp c.coinPos
  0<w → Budget σ w → base≤2^w → Layout (cap σ) N base p → Disjoint a p N topLog →
  a.ready (cap σ) (hypothetical a (TemporarySideJournal.observe c)) →
  (∀b∈g.items,b.1<N ∧ (c.mem (g.sideBase+b.1)).toNat≤1) →
  (∀b∈g.items,(perm b.1).or (v.cache b.1)=some (a.job.side b.1)) →
  base ≤ topLog → topLog+2*g.items.length < cap σ → g.sideBase+N ≤ g.dst →
  g.dst+3*g.items.length ≤ p.persistentSide → 2*(g.dst+3*g.items.length)<2^w →
  (c.mem 40).toNat=p.persistentSide → (c.mem 41).toNat=p.persistentFlag →
  (c.mem 42).toNat=p.querySide → (c.mem 43).toNat=p.queryFlag → (c.mem 60).toNat=topLog →
  At P pc (code pc) → c.pc=pc → cached c.mem p.persistentSide p.persistentFlag N perm → cached c.mem p.querySide p.queryFlag N temp →
  ∃ k,k ≤ cost g.items.length ∧ let d:=run P ω c k
    d.pc=endAt pc ∧ a.ready (cap σ) (TemporarySideJournal.observe d) ∧ d.coinPos=v.coins ∧
    cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N v.cache ∧
    (d.mem 60).toNat=topLog+v.log.length ∧ logAt topLog v.log (TemporarySideJournal.observe d).mem ∧
    d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → (i < g.dst ∨ g.dst+3*g.items.length ≤ i) → (∀a∈g.items.map Prod.fst,i≠g.sideBase+a) →
      (i < topLog ∨ topLog+v.log.length ≤ i) → i∉v.log → d.mem i=c.mem i) ∧
    (∀i,i<64 → i∉lowScratch → d.mem i=c.mem i) ∧
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,usedCells (run P ω c j) ≤ usedCells c+↑k+↑(7*g.items.length)

end DynApproxIdx.Main.NativePrepareSerializedSidePlan


