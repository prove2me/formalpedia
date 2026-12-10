-- Prove2me | Definitions.hex_80.hex_a4.Def_DynApproxIdx_Main_NativeTagProjection
-- name    : DynApproxIdx_Main_NativeTagProjection
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:33:36.965763+00:00
-- url     : https://prove2.me/theorems/80a425bd-11ef-558b-bc1b-7c502fa0317b
-- title:
--   Read a sorted rank array into a contiguous tag array
-- statement:
--   The RAM projects the stored numerical tag at each rank into a separate contiguous array while preserving both inputs.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation

namespace DynApproxIdx.Main.NativeTagProjection
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def source := Expr.load (reg 17+reg 62)
def key := Expr.load (reg 16+source)
def record := Cmd.store (reg 18+reg 62) key
def step := Cmd.seq record (incr 62)
def loop := Cmd.whileLt (reg 62) (reg 1) step
def program := Cmd.seq (.set 62 0) loop
def values (tags ids : List ℕ) := ids.map fun i=>tags[i]!

structure Input (R a b dest : ℕ) (tags ids : List ℕ) (s : NatState) : Prop where
  tagLow : 128 ≤ a
  idLow : 128 ≤ b
  destLow : 128 ≤ dest
  tagHigh : a+tags.length < R
  idHigh : b+ids.length < R
  destHigh : dest+ids.length < R
  tagSep : dest+ids.length ≤ a ∨ a+tags.length ≤ dest
  idSep : dest+ids.length ≤ b ∨ b+ids.length ≤ dest
  range : ∀j∈ids,j < tags.length
  tagFit : ∀j∈tags,j < R
  tagWords : wordsAt s.mem a tags
  idWords : wordsAt s.mem b ids
  tagReg : s.mem 16=a
  idReg : s.mem 17=b
  destReg : s.mem 18=dest
  countReg : s.mem 1=ids.length

def Spec : Prop :=
  (∀ (R a b dest : ℕ) (tags ids : List ℕ) (s : NatState),Input R a b dest tags ids s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 3*ids.length+2 ∧ BEval R program s cost d ∧
      wordsAt d.mem dest (values tags ids) ∧ d.mem 62=ids.length ∧ d.input=s.input ∧ d.output=s.output ∧
      Input R a b dest tags ids d ∧ ∀j,j≠62 → (j < dest ∨ dest+ids.length ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeTagProjection


