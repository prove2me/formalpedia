-- Prove2me | Definitions.hex_52.hex_c9.Def_DynApproxIdx_Main_NativeFringePacketBudget
-- name    : DynApproxIdx_Main_NativeFringePacketBudget
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:19:09.327393+00:00
-- url     : https://prove2.me/theorems/52c9c6fd-099d-5c23-bdd4-16361f02bb94
-- title:
--   Exact packet volume and total fringe work
-- statement:
--   A fringe level emits at most its current fringe length plus two input packets, whether it has one or two jobs. The exact request count is the compact job size. Summed over the levels, the packet count is at most the initial fringe size times the number of levels plus the quadratic boundary allowance.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_b5.hex_23.Def_DynApproxIdx_Main_NativeMixedFringeWalk

namespace DynApproxIdx.Main.NativeFringePacketBudget
open DynBrooks RangeTree.RAM NumericParsePass NativeSubstringCompression NativeSubstringPassInput NativeSubstringArmExecution NativeSubstringJobPair
open NativeFringeLayerController NativeHalfFringeDispatch OrderedNameTable SubstringFringeView

def Shape (a : Invocation) :=
  spells a.vocab a.job.plan.leftIds a.arm.left ∧ spells a.vocab a.job.plan.rightIds a.arm.right ∧
  a.job.plan.leftEnd=packet a.name a.arm.l ∧ a.job.plan.rightEnd=packet a.name a.arm.r

def namespaceSize (work : Work) := match work with | .one a=>a.job.N | .two b=>b.N

def Spec :=
  (∀ (R : ℕ) (s : NatState) (a : Invocation),a.ready R s → Shape a) ∧
  (∀ (R : ℕ) (s : NatState) (a : Invocation),NativeFringeLayerController.DataReady a R s → Shape a) ∧
  (∀j : Layer,j.work.matches j.jobs → j.work.all Shape →
    Work.total j.work ≤ j.view.fringe+2 ∧ (Work.req j.work).length=Work.total j.work ∧
    namespaceSize j.work = count j.work.first.job.t+Work.total j.work) ∧
  ∀ (size used : ℕ→ℕ) (n : ℕ),
    (∀i < n,size (i+1) ≤ size i+2) → (∀i < n,used i ≤ size i+2) →
    (∑ i ∈ Finset.range n,used i) ≤ n*(size 0+n+1)
end DynApproxIdx.Main.NativeFringePacketBudget


