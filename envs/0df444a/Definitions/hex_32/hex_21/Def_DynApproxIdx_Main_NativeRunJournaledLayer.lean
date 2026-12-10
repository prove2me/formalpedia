-- Prove2me | Definitions.hex_32.hex_21.Def_DynApproxIdx_Main_NativeRunJournaledLayer
-- name    : DynApproxIdx_Main_NativeRunJournaledLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:11:45.765975+00:00
-- url     : https://prove2.me/theorems/3221090e-ecca-513c-af6e-d7b3e894c34f
-- title:
--   Run-compression layer with an explicit journal save
-- statement:
--   A deterministic run layer saves the current journal cursor in a dedicated header word, emits the measured fringes and refreshes the width plane, and restores the cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_35.hex_85.Def_DynApproxIdx_Main_NativeRunSampledLayer
import Definitions.hex_bd.hex_71.Def_DynApproxIdx_Main_NativeFringeLayerWidthStep

namespace DynApproxIdx.Main.NativeRunJournaledLayer
open DynBrooks RangeTree.RAM SignatureArena NativeNumericFormation
open NativeParseInfo NativeSubstringCompression NativeFringeLayerController NativeSubstringArmExecution SubstringFringeView NativeFragmentEndpoint
open RangeTree.RAM.Expr (reg)

def slot (header : ℕ) := header+17
def save := Cmd.store (pointer 63 17) (reg 60)
def restore := Cmd.set 60 (cell 63 17)
def program := Cmd.seq save (.seq (NativeFringeLayerWidthStep.program .runs) restore)

def Ready (R wb : ℕ) (j : Layer) (s : NatState) :=
  let f:=j.work.first
  let p:=slot f.header
  kind j.step=.runs ∧ 128 ≤ f.header ∧ p < R ∧ wb ≥ 128 ∧ s.mem 63=f.header ∧ s.mem 60 < R ∧
  NativeFringeLayerWidthStep.Valid j R wb (s.put p (s.mem 60)) ∧
  (p < j.q+10 ∨ j.q+19 ≤ p) ∧ (p < j.out ∨ j.out+19 ≤ p) ∧
  (p < f.job.top ∨ f.job.top+j.work.space ≤ p) ∧ (p < f.job.plan.dst ∨ f.job.last ≤ p) ∧
  (p < wb ∨ wb+NativeFringeLayerWidthStep.high j ≤ p)

def Spec := (∀ (R wb : ℕ) (j : Layer) (s : NatState),Ready R wb j s →
  ∃ (cost words : ℕ) (z d : NatState) (L : List ParseSymbol) (t : OrderedNameTable.Table) (left right : Slab),
    let v:=j.next
    let f:=j.work.first
    cost ≤ 192*(NativeFragmentEndpoint.depth j.tree+1)+73+j.work.ticks+3*v.fringe+7 ∧
    BEval R program s cost d ∧
    NativeFringeLayerWidthStep.Output j R wb (s.put (slot f.header) (s.mem 60)) (cost-2) words z L t left right ∧
    d.mem 60=s.mem 60 ∧ d.mem 23=s.mem 23 ∧ d.mem 63=s.mem 63 ∧
    d.input=s.input ∧ d.output=s.output ∧ (∀i,i≠60 → d.mem i=z.mem i) ∧
    (∀i,i≠slot f.header → i∉NativeFringeLayerWidthStep.touched →
      (i < j.q+10 ∨ j.q+19 ≤ i) → (i < j.out ∨ j.out+19 ≤ i) →
      (i < f.job.top ∨ f.job.top+words ≤ i) → (i < f.job.plan.dst ∨ f.job.last ≤ i) → (i < f.header+3 ∨ f.header+11 ≤ i) →
      (i < wb ∨ wb+L.length ≤ i) → d.mem i=s.mem i)) ∧ program.room
end DynApproxIdx.Main.NativeRunJournaledLayer


