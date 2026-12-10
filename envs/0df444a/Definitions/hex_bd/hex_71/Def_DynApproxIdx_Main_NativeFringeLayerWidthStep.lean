-- Prove2me | Definitions.hex_bd.hex_71.Def_DynApproxIdx_Main_NativeFringeLayerWidthStep
-- name    : DynApproxIdx_Main_NativeFringeLayerWidthStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:45:59.851384+00:00
-- url     : https://prove2.me/theorems/bd71d645-f9ed-532f-bfb5-11f3fd1ff837
-- title:
--   Space-separated layer transition with a refreshed canonical width table
-- statement:
--   Under a disjoint allocation for the width plane, interning heap and descriptor slabs, a single RAM command advances the substring view and installs every new width. Its cost is the measured split and job execution bound plus three steps per output row and seven fixed steps.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Substring recompression with shared vocabulary and per-symbol widths.

import Definitions.hex_dd.hex_07.Def_DynApproxIdx_Main_NativeRefreshFringeWidths
import Definitions.hex_14.hex_72.Def_DynApproxIdx_Main_NativeFringeSlabPlacement

namespace DynApproxIdx.Main.NativeFringeLayerWidthStep
open NativeFringeLayerController NativeFringeSlabPlacement NativeSubstringArmExecution
open NativeFragmentEndpoint NativeFragmentSplit NativeNumericFormation NativeParseInfo SubstringFringeView OrderedNameTable RangeTree.RAM

def program (mode : Pass) :=
  Cmd.seq (NativeFringeLayerController.program mode) NativeRefreshFringeWidths.program

def high (j : Layer) := j.work.first.vocab.length + newNames j.work

def Valid (j : Layer) (R wb : ℕ) (s : NatState) :=
  let f:=j.work.first
  j.ready R s ∧ NativePatchRelay.widthPlane wb s.mem f.vocab ∧ 128 ≤ wb ∧
  f.job.top+j.work.space≤wb ∧ wb+high j≤f.job.plan.dst ∧ s.mem f.header=wb ∧
  (∀x∈j.next.left++j.next.right,x.spell.length<R)

def touched := NativeFringeLayerController.touched ∪ NativeRefreshFringeWidths.touched

def Output (j : Layer) (R wb : ℕ) (s : NatState)
    (cost words : ℕ) (d : NatState) (L : List ParseSymbol) (t : Table) (left right : Slab) :=
  let f:=j.work.first;let v:=j.next
    cost≤192*(NativeFragmentEndpoint.depth j.tree+1)+71+j.work.ticks+3*v.fringe+7 ∧ words≤j.work.space ∧
    BEval R (program (kind j.step)) s cost d ∧ Outputs f f.job.top words R v d L t left right ∧
    NativePatchRelay.widthPlane wb d.mem L ∧ L.length ≤ high j ∧
    d.mem (j.out+1)=v.first ∧ d.mem (j.out+2)=v.stop ∧
    v.tokens (j.step.apply j.word)=j.step.apply (j.view.tokens j.word) ∧ v.fringe≤j.view.fringe+2 ∧ v.first≤v.stop ∧ v.stop≤(j.step.apply j.word).length ∧
    d.input=s.input ∧ d.output=s.output ∧
    ∀i,i∉touched → (i<j.q+10 ∨ j.q+19 ≤ i) → (i<j.out ∨ j.out+19 ≤ i) →
      (i<f.job.top ∨ f.job.top+words ≤ i) → (i<f.job.plan.dst ∨ f.job.last ≤ i) → (i<f.header+3 ∨ f.header+11 ≤ i) →
      (i < wb ∨ wb+L.length ≤ i) → d.mem i=s.mem i

def Result (j : Layer) (R wb : ℕ) (s : NatState) :=
  ∃ (cost words : ℕ) (d : NatState) (L : List ParseSymbol) (t : Table) (left right : Slab),
    Output j R wb s cost words d L t left right

def Spec := (∀ (R wb : ℕ) (j : Layer) (s : NatState), Valid j R wb s → Result j R wb s) ∧ ∀mode,(program mode).room
end DynApproxIdx.Main.NativeFringeLayerWidthStep


