-- Prove2me | Definitions.hex_46.hex_65.Def_DynApproxIdx_Main_NativeMirrorDescriptorWidths
-- name    : DynApproxIdx_Main_NativeMirrorDescriptorWidths
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:37:29.212435+00:00
-- url     : https://prove2.me/theorems/46650a60-6bae-58fa-85a5-765767a87765
-- title:
--   Maintain a sparse width table from actual named descriptors
-- statement:
--   The word RAM visits the actual emitted rows and updates the reserved width table at their name identifiers, preserving every unrelated word.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_07.hex_bb.Def_DynApproxIdx_Main_NativePatchRelay

namespace DynApproxIdx.Main.NativeMirrorDescriptorWidths
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def idWord := Expr.load (reg 59+5)
def spanWord := Expr.load (reg 59+4)
def target := reg 14+reg 55
def store := Cmd.store target (reg 15)
def step := Cmd.seq (.set 55 idWord)
  (.seq (.set 15 spanWord) (.seq store (.set 59 (reg 59+6))))
def program := Cmd.whileLt (reg 59) (reg 60) step

def records (a : ℕ) (rows : List (ℕ×ℕ)) (m : ℕ→ℕ) : Prop :=
  ∀i<rows.length,m (a+6*i+5)=rows[i]!.1 ∧ m (a+6*i+4)=rows[i]!.2

structure Input (R a wb N : ℕ) (rows : List (ℕ×ℕ)) (s : NatState) : Prop where
  region : 128 ≤ a ∧ 128 ≤ wb ∧ a+6*rows.length < R ∧ wb+N < R
  apart : NativePatchRelay.sep a (6*rows.length) wb N
  fields : s.mem 14=wb ∧ s.mem 59=a ∧ s.mem 60=a+6*rows.length
  data : records a rows s.mem
  widths : ∀id width,(id,width)∈rows → id<N ∧ width<R
  consistent : ∀id u v,(id,u)∈rows → (id,v)∈rows → u=v

def Spec : Prop :=
  (∀ (R a wb N : ℕ) (rows : List (ℕ×ℕ)) (s : NatState),Input R a wb N rows s →
    ∃ d,BEval R program s (5*rows.length+1) d ∧ d.mem 59=a+6*rows.length ∧
      (∀id width,(id,width)∈rows → d.mem (wb+id)=width) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉([15,55,59] : List ℕ) → (∀id span,(id,span)∈rows → i≠wb+id) → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeMirrorDescriptorWidths


