-- Prove2me | Definitions.hex_e0.hex_e5.Def_DynApproxIdx_Main_NativeErrataRebindMajority
-- name    : DynApproxIdx_Main_NativeErrataRebindMajority
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:33:07.036418+00:00
-- url     : https://prove2.me/theorems/e0e51d5e-77de-556e-9e78-90067a70443e
-- title:
--   Retain the selected majority row while restoring the original catalog order
-- statement:
--   The RAM saves the chosen descriptor beside the original rank table and switches the depth-tagging cursors back to that table.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_96.hex_e8.Def_DynApproxIdx_Main_NativePackedDepthRouting

namespace DynApproxIdx.Main.NativeErrataRebindMajority
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeRopePrefix (value put)

def program := cmds [.set 60 (.load (value 24+value 20)),.store (value 31+value 25) (reg 60),
  put 24 (value 31),put 20 (value 25)]

structure Input (R g sorted original rank count row : ℕ) (s : NatState) : Prop where
  header : 128 ≤ g ∧ g+32 < R
  bounds : 128 ≤ sorted ∧ sorted+rank < R ∧ 128 ≤ original ∧ original+count < R ∧ row < R
  apart : original+count < g ∨ g+32 ≤ original+count
  selects : s.mem 6=g ∧ s.mem (g+24)=sorted ∧ s.mem (g+20)=rank ∧ s.mem (g+25)=count ∧ s.mem (g+31)=original
  pointer : s.mem (sorted+rank)=row

def Spec : Prop :=
  (∀ (R g sorted original rank count row : ℕ) (s : NatState),Input R g sorted original rank count row s →
    ∃ d,BEval R program s 4 d ∧ d.mem 6=g ∧ d.mem (g+24)=original ∧ d.mem (g+20)=count ∧
      d.mem (original+count)=row ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠60 → j≠g+24 → j≠g+20 → j≠original+count → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataRebindMajority


