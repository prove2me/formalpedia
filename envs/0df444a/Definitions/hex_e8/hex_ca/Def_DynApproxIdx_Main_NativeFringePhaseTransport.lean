-- Prove2me | Definitions.hex_e8.hex_ca.Def_DynApproxIdx_Main_NativeFringePhaseTransport
-- name    : DynApproxIdx_Main_NativeFringePhaseTransport
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:53:54.359866+00:00
-- url     : https://prove2.me/theorems/e8ca1c6c-c868-5c51-b6ef-86dae856fb86
-- title:
--   Preserve the next fringe plan across the preceding side scan
-- statement:
--   Preparing one arm leaves another compact arm ready under its own hypothetical bit plane, when the immutable read spans are separated from packet scratch, the materialized plane and the query journal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sequential preparation of two substring fringes.

import Definitions.hex_78.hex_6c.Def_DynApproxIdx_Main_NativeFringeInvocationFrame

namespace DynApproxIdx.Main.NativeFringePhaseTransport
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringPassInput NativeReadyPartitionInvocation NativeJointFringePartition

def Clear (a b : Invocation) (p : Planes) :=
  a.job.plan.sideBase=b.job.plan.sideBase ∧ a.job.plan.dst=b.job.plan.dst ∧
  a.job.plan.dst+3*a.job.n ≤ b.header ∧ a.job.plan.dst+3*a.job.n ≤ b.instruction

/-- After preparing a sibling's requests, the next arm may still assume its
own hypothetical partition. The sibling's actual bits are not treated as the
new arm's bits. -/
def Spec := ∀ (R w N top : ℕ) (a b : Invocation) (p : Planes) (perm temp : Cache)
    (ω : ℕ→BitVec w) (s d : Config w),
  Clear a b p → a.job.plan.sideBase+N ≤ a.job.plan.dst → Disjoint b p N top → 128 ≤ a.job.plan.sideBase →
  (∀i∈ids a,i<N) →
  b.ready R (hypothetical b ((TemporarySideJournal.observe s).put 62 b.instruction)) →
  let v:=visit p perm ω (ids a) temp s.coinPos
  (∀i,128 ≤ i → (i < a.job.plan.dst ∨ a.job.plan.dst+3*a.job.n ≤ i) →
    (∀j∈ids a,i≠a.job.plan.sideBase+j) → (i < top ∨ top+v.log.length ≤ i) → i∉v.log → d.mem i=s.mem i) →
  (d.mem 62).toNat=b.instruction → d.mem 63=s.mem 63 →
  b.ready R (hypothetical b (TemporarySideJournal.observe d))
end DynApproxIdx.Main.NativeFringePhaseTransport


