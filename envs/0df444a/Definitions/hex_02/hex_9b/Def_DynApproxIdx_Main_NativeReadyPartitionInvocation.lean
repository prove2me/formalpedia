-- Prove2me | Definitions.hex_02.hex_9b.Def_DynApproxIdx_Main_NativeReadyPartitionInvocation
-- name    : DynApproxIdx_Main_NativeReadyPartitionInvocation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:43:50.605033+00:00
-- url     : https://prove2.me/theorems/029beebc-3f57-581e-ae74-1b68036e0b3b
-- title:
--   Establish compression readiness after the random side plane is prepared
-- statement:
--   If a serialized compression job satisfies its invariants with hypothetical canonical side bits, the disjoint output of the physical partition preparation establishes the same invariants on the real RAM. The retained dictionary, descriptor arrays and immutable job words supply the other operands.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Physical composition of random partition preparation and substring recompression.

import Definitions.hex_dc.hex_96.Def_DynApproxIdx_Main_NativePartitionArmArguments

namespace DynApproxIdx.Main.NativeReadyPartitionInvocation
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringPassInput NativeOrderedLookup SignatureArena

def hypothetical (a : Invocation) (s : NatState) : NatState :=
  let g:=a.job.plan
  {s with mem:=fun i=>if g.sideBase ≤ i ∧ i < g.sideBase+g.radix then flag a.job.side (i-g.sideBase) else s.mem i}

/-- Compaction reads below the side plane, or in the two immutable records
between the output packets and the temporary random-side cache. -/
def Disjoint (a : Invocation) (p : Planes) (N topLog : ℕ) :=
  let g:=a.job.plan
  a.job.top≤g.sideBase ∧ g.widthBase+g.radix≤g.sideBase ∧
  g.leftBase+6*g.leftIds.length≤g.sideBase ∧ g.rightBase+6*g.rightIds.length≤g.sideBase ∧
  g.sideBase+g.radix≤g.dst ∧ g.dst+3*g.items.length≤a.header ∧ g.dst+3*g.items.length≤a.instruction ∧
  a.header+7 ≤ p.querySide ∧ a.instruction+8 ≤ p.querySide ∧ p.querySide+N ≤ p.queryFlag ∧ p.queryFlag+N≤topLog

def Spec := ∀ (R w N topLog : ℕ) (a : Invocation) (p : Planes) (perm temp : Cache)
    (ω : ℕ→BitVec w) (s d : Config w),
  0<w → Disjoint a p N topLog → a.ready R (hypothetical a (TemporarySideJournal.observe s)) →
  let g:=a.job.plan
  let ids:=g.items.map Prod.fst
  let v:=visit p perm ω ids temp s.coinPos
  (∀b∈g.items,b.1<N) →
  (∀i,128 ≤ i → (i < g.dst ∨ g.dst+3*g.items.length ≤ i) → (∀a∈ids,i≠g.sideBase+a) →
    (i < topLog ∨ topLog+v.log.length ≤ i) → i∉v.log → d.mem i=s.mem i) →
  d.mem 62=s.mem 62 → d.mem 63=s.mem 63 →
  (∀b∈g.items,(perm b.1).or (v.cache b.1)=some (a.job.side b.1) ∧ d.mem (g.sideBase+b.1)=word (a.job.side b.1)) →
  a.ready R (TemporarySideJournal.observe d)
end DynApproxIdx.Main.NativeReadyPartitionInvocation


