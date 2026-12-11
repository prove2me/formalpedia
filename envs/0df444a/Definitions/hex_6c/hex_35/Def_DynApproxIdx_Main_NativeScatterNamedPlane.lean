-- Prove2me | Definitions.hex_6c.hex_35.Def_DynApproxIdx_Main_NativeScatterNamedPlane
-- name    : DynApproxIdx_Main_NativeScatterNamedPlane
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:52:15.530271+00:00
-- url     : https://prove2.me/theorems/6c353da8-1b63-507b-92b2-481dddd7311e
-- title:
--   Copy or clear physical side words at emitted names
-- statement:
--   A linear native scan copies or clears a disjoint side plane at the exact identifiers supplied by the actual descriptor buffer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_46.hex_65.Def_DynApproxIdx_Main_NativeMirrorDescriptorWidths

namespace DynApproxIdx.Main.NativeScatterNamedPlane
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def idWord := Expr.load (reg 59+5)
def value (copy : Bool) : Expr := if copy then .load (reg 13+reg 55) else 0
def target := reg 14+reg 55
def store := Cmd.store target (reg 15)
def step (copy : Bool) := Cmd.seq (.set 55 idWord)
  (.seq (.set 15 (value copy)) (.seq store (.set 59 (reg 59+6))))
def program (copy : Bool) := Cmd.whileLt (reg 59) (reg 60) (step copy)

def records (a : ℕ) (ids : List ℕ) (m : ℕ→ℕ) : Prop :=
  ∀ i < ids.length,m (a+6*i+5)=ids[i]!

structure Input (R a src dst N : ℕ) (copy : Bool) (ids : List ℕ) (words : ℕ→ℕ) (s : NatState) : Prop where
  region : 128 ≤ a ∧ 128 ≤ src ∧ 128 ≤ dst ∧ a+6*ids.length < R ∧ src+N < R ∧ dst+N < R
  apart : NativePatchRelay.sep a (6*ids.length) dst N ∧ NativePatchRelay.sep src N dst N
  fields : s.mem 13=src ∧ s.mem 14=dst ∧ s.mem 59=a ∧ s.mem 60=a+6*ids.length
  data : records a ids s.mem
  source : ∀id∈ids,id<N ∧ words id<R ∧ (if copy then s.mem (src+id)=words id else words id=0)

def Spec : Prop :=
  (∀ (R a src dst N : ℕ) (copy : Bool) (ids : List ℕ) (words : ℕ→ℕ) (s : NatState),Input R a src dst N copy ids words s →
    ∃ d,BEval R (program copy) s (5*ids.length+1) d ∧ d.mem 59=a+6*ids.length ∧
      (∀id∈ids,d.mem (dst+id)=words id) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉([15,55,59] : List ℕ) → (∀id∈ids,i≠dst+id) → d.mem i=s.mem i) ∧
  ∀copy,(program copy).room
end DynApproxIdx.Main.NativeScatterNamedPlane


