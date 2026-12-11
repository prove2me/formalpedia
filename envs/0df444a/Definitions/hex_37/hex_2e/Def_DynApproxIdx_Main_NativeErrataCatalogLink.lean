-- Prove2me | Definitions.hex_37.hex_2e.Def_DynApproxIdx_Main_NativeErrataCatalogLink
-- name    : DynApproxIdx_Main_NativeErrataCatalogLink
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:19:07.803118+00:00
-- url     : https://prove2.me/theorems/372ec440-db37-5b6c-8fb8-b6e1aec82d44
-- title:
--   Read or write one physical errata catalog link
-- statement:
--   A subtree or singleton pivot and a catalog lane identify a unique word in the block directory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_02.hex_0f.Def_DynApproxIdx_Main_NativeErrataRoutedWalkStart

namespace DynApproxIdx.Main.NativeErrataCatalogLink
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def lanes := 8
def slot (dir rank pivot lane : ℕ) := dir+lanes*(2*rank+pivot)+lane
def physical := reg 11+8*(2*((reg 9-reg 8)/4)+reg 10)+reg 12
def bind := Cmd.set 14 physical
def write := Cmd.seq bind (.store (reg 14) (reg 13))
def read := Cmd.seq bind (.set 13 (.load (reg 14)))

structure Input (R base dir count rank pivot lane : ℕ) (s : NatState) : Prop where
  length : rank < count ∧ pivot < 2 ∧ lane < lanes
  bounds : 128 ≤ base ∧ 128 ≤ dir ∧ base+4*count < R ∧ dir+16*count < R
  fields : s.mem 8=base ∧ s.mem 9=base+4*rank ∧ s.mem 10=pivot ∧ s.mem 11=dir ∧ s.mem 12=lane

def Spec : Prop :=
  (∀ (dir count rank pivot lane r p l : ℕ),rank<count → pivot<2 → lane<lanes →
    r<count → p<2 → l<lanes →
    (slot dir rank pivot lane=slot dir r p l ↔ rank=r ∧ pivot=p ∧ lane=l) ∧ slot dir rank pivot lane < dir+16*count) ∧
  (∀ (R base dir count rank pivot lane : ℕ) (s : NatState),Input R base dir count rank pivot lane s →
    let a:=slot dir rank pivot lane
    (s.mem 13<R → ∃ d,BEval R write s 2 d ∧ d.mem a=s.mem 13 ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i≠14 → i≠a → d.mem i=s.mem i) ∧
    (s.mem a<R → ∃ d,BEval R read s 2 d ∧ d.mem 13=s.mem a ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i≠13 → i≠14 → d.mem i=s.mem i)) ∧ write.room ∧ read.room
end DynApproxIdx.Main.NativeErrataCatalogLink


