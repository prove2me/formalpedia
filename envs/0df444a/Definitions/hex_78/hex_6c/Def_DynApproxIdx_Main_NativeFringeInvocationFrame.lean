-- Prove2me | Definitions.hex_78.hex_6c.Def_DynApproxIdx_Main_NativeFringeInvocationFrame
-- name    : DynApproxIdx_Main_NativeFringeInvocationFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:52:48.696725+00:00
-- url     : https://prove2.me/theorems/786c2f3f-baf1-55f8-a29e-59c4ce64308a
-- title:
--   Transport a fringe invocation through its exact read footprint
-- statement:
--   The serialized job remains ready if both operand registers, its dictionary heap, job records, input descriptor ranges and width plane are preserved, and all required side words match the planned bits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of physically sampled substring fringes.

import Definitions.hex_42.hex_44.Def_DynApproxIdx_Main_NativeJointFringePartition

namespace DynApproxIdx.Main.NativeFringeInvocationFrame
open RangeTree.RAM NativeSubstringArmExecution NativeSubstringPassInput

def Within (p n i : ℕ) := p ≤ i ∧ i < p+n

def footprint (a : Invocation) (i : ℕ) :=
  let g:=a.job.plan
  (128 ≤ i ∧ i < a.job.top) ∨ Within a.header 7 i ∨ Within a.instruction 8 i ∨
    Within g.leftBase (6*g.leftIds.length) i ∨ Within g.rightBase (6*g.rightIds.length) i ∨ Within g.widthBase g.radix i

/-- Only the concrete read spans and the side cells actually consumed by the
serialized job are needed to reproduce its readiness invariant. -/
def Spec := ∀ (R : ℕ) (a : Invocation) (s d : NatState),
  a.ready R s →
  d.mem 62=s.mem 62 → d.mem 63=s.mem 63 →
  (∀i,footprint a i → d.mem i=s.mem i) →
  (∀b∈a.job.plan.items,d.mem (a.job.plan.sideBase+b.1)=flag a.job.side b.1) →
  a.ready R d
end DynApproxIdx.Main.NativeFringeInvocationFrame


