-- Prove2me | Definitions.hex_6c.hex_02.Def_DynApproxIdx_Main_NativeDecodeStaticBlock
-- name    : DynApproxIdx_Main_NativeDecodeStaticBlock
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:13:50.157553+00:00
-- url     : https://prove2.me/theorems/6c02bc50-db72-5ae5-8cb9-507855a063cc
-- title:
--   Compile a closed static build block into suspended machine instructions
-- statement:
--   Every instruction in an eligible native block decodes, uses the reserved register bank, and branches within the declared program boundary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ea.hex_ed.Def_DynApproxIdx_Main_NativeIsolatedStaticSource

namespace DynApproxIdx.Main.NativeDecodeStaticBlock
open DynBrooks RangeTree.RAM
open NativeSharedBuildStep (decode)
open NativeBuildSourceTrace (Encodes)

def primitive : Prim → Prop
  | .read _ | .write _ => False
  | .one j => j<128
  | .copy d r | .load d r | .store d r => d<128 ∧ r<128
  | .add d x y | .sub d x y | .mul d x y | .div d x y | .mod d x y | .shift d x y =>
    d<128 ∧ x<128 ∧ y<128

def safe : Block → Prop
  | .skip => True
  | .prim p => primitive p
  | .seq x y => safe x ∧ safe y
  | .branch j x y => j<128 ∧ safe x ∧ safe y
  | .loop j x => j<128 ∧ safe x

def ready (bound : ℕ) (o : NativeSharedBuildStep.Op) :=
  (∀i∈o.regs,i<128) ∧ (∀i∈o.jumps,i≤bound)

def translated (b : Block) (pc : ℕ) :=
  (b.code pc).map (fun i=>(decode i).getD (.jump 0))

def Spec : Prop :=
  (∀ (b : Block) (pc : ℕ),safe b →
    (b.code pc).length=b.size ∧
    ∀i∈b.code pc,∃o,decode i=some o ∧ ready (pc+b.size) o) ∧
  ∀ (b : Block),safe b →
    (translated b 0).length=b.size ∧ Encodes (b.code 0) (translated b 0) ∧
    ∀o∈translated b 0,ready b.size o
end DynApproxIdx.Main.NativeDecodeStaticBlock


