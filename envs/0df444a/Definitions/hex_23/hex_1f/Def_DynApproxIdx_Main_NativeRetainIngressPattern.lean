-- Prove2me | Definitions.hex_23.hex_1f.Def_DynApproxIdx_Main_NativeRetainIngressPattern
-- name    : DynApproxIdx_Main_NativeRetainIngressPattern
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:13:56.166496+00:00
-- url     : https://prove2.me/theorems/231f8968-7f7a-52c9-bff7-3ad24a39573a
-- title:
--   Retain the actual pattern for late rejection
-- statement:
--   The word RAM copies the bounded raw pattern to the canonical fallback buffer, preserving the input and both physical arrays.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_0e.hex_63.Def_DynApproxIdx_Main_NativeBindQueryIngress
import Definitions.hex_fa.hex_75.Def_DynApproxIdx_Main_NativeCopyCatalogReferences

namespace DynApproxIdx.Main.NativeRetainIngressPattern
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open FixedScaleQueryArena (frame limit)
open NativeBindQueryIngress (raw)
open NativeNumericFormation (wordsAt)

def source := 75*(reg 63/80)
def target := reg 63/80-8*Expr.load (reg 63+26)
def count := Expr.load (.lit NativeQueryInputHeader.lengthCell)
def bind := Cmd.seq (.set 8 source) (.seq (.set 9 count) (.set 60 target))
def program := Cmd.seq bind NativeCopyCatalogReferences.program
def stored (U H : ℕ) := NativeEnterRejectedMode.pattern U (NativePermanentEditLayout.inverse U H)
def regs : List ℕ := [8,9,60,62]

structure Input (R U H : ℕ) (pat : List ℕ) (s : NatState) : Prop where
  region : 256 ≤ U ∧ 82*limit U H+32 < R ∧ pat.length ≤ U
  fields : s.mem 63=frame U H ∧ s.mem (frame U H+26)=U ∧ s.mem NativeQueryInputHeader.lengthCell=pat.length
  rawWords : wordsAt s.mem (raw U H) pat
  fits : ∀j∈pat,j < R

def Spec : Prop :=
  (∀ (R U H : ℕ) (pat : List ℕ) (s : NatState),Input R U H pat s →
    ∃ d,BEval R program s (3*pat.length+5) d ∧
      wordsAt d.mem (stored U H) pat ∧ wordsAt d.mem (raw U H) pat ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉regs → (i<stored U H ∨ stored U H+pat.length ≤ i) → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeRetainIngressPattern


