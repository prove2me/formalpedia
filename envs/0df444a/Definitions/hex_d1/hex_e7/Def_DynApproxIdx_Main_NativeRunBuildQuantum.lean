-- Prove2me | Definitions.hex_d1.hex_e7.Def_DynApproxIdx_Main_NativeRunBuildQuantum
-- name    : DynApproxIdx_Main_NativeRunBuildQuantum
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:50:56.682879+00:00
-- url     : https://prove2.me/theorems/d1e7206f-301d-567f-90bc-3628bb36c7bd
-- title:
--   Pause and resume an ordinary static build under a bounded credit
-- statement:
--   The physical RAM advances a suspended build until the available instruction credit is exhausted or the build reaches its endpoint.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_46.hex_cc.Def_DynApproxIdx_Main_NativeStaticBuildDispatch
import Definitions.hex_88.hex_b5.Def_DynApproxIdx_Main_NativeWordBlockExecution

namespace DynApproxIdx.Main.NativeRunBuildQuantum
open DynBrooks RangeTree.RAM
open NativeSharedBuildStep (Ready image visible update accessible)
open NativeStaticBuildDispatch (testPC stepCode Summary)

def zeroFlag := Block.prim (.sub 12 12 12)
def boundTest (n : ℕ) := Block.seq (.prim (.load 8 63)) (.seq (testPC n)
  (.branch 10 (.seq zeroFlag (.prim (.sub 12 12 11))) zeroFlag))
def burn := Block.seq (.prim (.one 13)) (.prim (.sub 11 11 13))
def body (ops : List NativeSharedBuildStep.Op) := Block.seq (stepCode ops) (.seq burn (boundTest ops.length))
def repeatSteps (ops : List NativeSharedBuildStep.Op) := Block.loop 12 (body ops)
def block (ops : List NativeSharedBuildStep.Op) := Block.seq (boundTest ops.length) (repeatSteps ops)
def ticks (ops : List NativeSharedBuildStep.Op) (credit : ℕ) :=
  (boundTest ops.length).size+2+credit*((body ops).size+2)

def Stable {w : ℕ} (a b : State w) :=
  b.input=a.input ∧ b.output=a.output ∧ (∀i,i=63 ∨ 128 ≤ i → b.mem i=a.mem i)

def Hop {w : ℕ} (f : ℕ) (ops : List NativeSharedBuildStep.Op) (s d : State w) :=
  let p:=(s.mem f).toNat
  ∃ o,ops[p]?=some o ∧ (∀j∈o.regs,j < 128) ∧ (∀r,o.indirect=some r → accessible f (image f s r).toNat) ∧
    (d.mem f).toNat=o.destination f s p ∧
    (∀i,visible f i → image f d i=update (image f s) (o.writes f s) i) ∧ d.input=s.input ∧ d.output=s.output

inductive Trace {w : ℕ} (f : ℕ) (ops : List NativeSharedBuildStep.Op) : ℕ → State w → State w → Prop
  | zero {s d} (same : Stable s d) : Trace f ops 0 s d
  | more {s u d n} (a : Hop f ops s u) (b : Trace f ops n u d) : Trace f ops (n+1) s d

structure Contract {w : ℕ} (f : ℕ) (ops : List NativeSharedBuildStep.Op) (I : State w → Prop) : Prop where
  frame : 128 ≤ f ∧ f+129 < 2^w
  ceiling : 2*(ops.length+1) < 2^w
  stable : ∀s d,Stable s d → I s → I d
  control : ∀s,I s → (s.mem 63).toNat=f ∧ (s.mem f).toNat≤ops.length
  ready : ∀s (o : NativeSharedBuildStep.Op),I s → ops[(s.mem f).toNat]?=some o → Ready f (s.mem f).toNat o s
  advance : ∀s d (o : NativeSharedBuildStep.Op),I s → ops[(s.mem f).toNat]?=some o →
    Summary f (s.mem f).toNat o s d → I d

def Finish {w : ℕ} (f credit used : ℕ) (ops : List NativeSharedBuildStep.Op) (I : State w → Prop) (s d : State w) :=
  used ≤ credit ∧ (d.mem 11).toNat=credit-used ∧ ((d.mem f).toNat=ops.length ∨ used=credit) ∧
    I d ∧ Trace f ops used s d

def Run : Prop :=
  ∀ (w f credit : ℕ) (ops : List NativeSharedBuildStep.Op) (I : State w → Prop) (s : State w),
    Contract f ops I → I s → 2*credit < 2^w → (s.mem 11).toNat=credit →
    ∃ (cost used : ℕ) (d : State w),cost ≤ ticks ops credit ∧ Exec (block ops) s cost d ∧ Finish f credit used ops I s d

def Spec : Prop :=
  ∀ (w f credit pc : ℕ) (ops : List NativeSharedBuildStep.Op) (I : State w → Prop)
    (P : Program) (η : ℕ → BitVec w) (c : Config w),Contract f ops I → I (view c) → 2*credit < 2^w →
    (c.mem 11).toNat=credit → c.pc=pc → At P pc ((block ops).code pc) →
    ∃ (cost used : ℕ),cost ≤ ticks ops credit ∧ let d:=run P η c cost
      d.pc=pc+(block ops).size ∧ Finish f credit used ops I (view c) (view d) ∧
      (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,(run P η c j).coinPos=c.coinPos
end DynApproxIdx.Main.NativeRunBuildQuantum


