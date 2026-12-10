-- Prove2me | Definitions.hex_14.hex_72.Def_DynApproxIdx_Main_NativeFringeSlabPlacement
-- name    : DynApproxIdx_Main_NativeFringeSlabPlacement
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:44:56.268225+00:00
-- url     : https://prove2.me/theorems/14720cdf-1fd2-5206-96e5-9a164d4fb912
-- title:
--   Space intervals of the physical substring layer output
-- statement:
--   The physical layer transition places the two descriptor slabs wholly inside the original reservation. The number of added dictionary entries is bounded by the combined number of compact items in the jobs. The bound also holds when one fringe and the shared middle are exhausted.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Scratch layout and vocabulary growth for compressed substring views.

import Definitions.hex_be.hex_fb.Def_DynApproxIdx_Main_NativeFringeLayerController

namespace DynApproxIdx.Main.NativeFringeSlabPlacement
open NativeFringeLayerController NativeSubstringArmExecution
open NativeFragmentEndpoint NativeFragmentSplit NativeNumericFormation NativeParseInfo SubstringFringeView OrderedNameTable RangeTree.RAM

def newNames : Work → ℕ
  | .one a => a.job.n
  | .two b => b.left.job.n+b.right.job.n

def Within (a : Invocation) (s : Slab) := a.job.plan.dst ≤ s.start ∧ s.start+6*s.rows.length ≤ a.job.last

def Result (j : Layer) (R : ℕ) (s : NatState) :=
  let f:=j.work.first;let v:=j.next
  ∃ (cost words : ℕ) (d : NatState) (L : List ParseSymbol) (t : Table) (left right : Slab),
    cost≤192*(NativeFragmentEndpoint.depth j.tree+1)+71+j.work.ticks ∧ words≤j.work.space ∧ BEval R (NativeFringeLayerController.program (kind j.step)) s cost d ∧
    Outputs f f.job.top words R v d L t left right ∧ Within f left ∧ Within f right ∧ L.length ≤ f.vocab.length + newNames j.work ∧ d.mem (j.out+1)=v.first ∧ d.mem (j.out+2)=v.stop ∧
    v.tokens (j.step.apply j.word)=j.step.apply (j.view.tokens j.word) ∧ v.fringe≤j.view.fringe+2 ∧ v.first≤v.stop ∧ v.stop≤(j.step.apply j.word).length ∧
    d.input=s.input ∧ d.output=s.output ∧
    ∀i,i∉touched → (i<j.q+10 ∨ j.q+19 ≤ i) → (i<j.out ∨ j.out+19 ≤ i) →
      (i<f.job.top ∨ f.job.top+words ≤ i) → (i<f.job.plan.dst ∨ f.job.last ≤ i) → (i<f.header+3 ∨ f.header+11 ≤ i) → d.mem i=s.mem i

def Spec := ∀ (R : ℕ) (j : Layer) (s : NatState),j.ready R s → Result j R s
end DynApproxIdx.Main.NativeFringeSlabPlacement


