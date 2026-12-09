-- Prove2me | Definitions.hex_fa.hex_73.Def_DynApproxIdx_Main_NativeCompanionSchedule
-- name    : DynApproxIdx_Main_NativeCompanionSchedule
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:11:30.490383+00:00
-- url     : https://prove2.me/theorems/fa738b0c-29d2-5f10-85f6-0cf6cf1ad764
-- title:
--   Native callback scheduling on the freshly allocated persistent splice interval
-- statement:
--   A linked word-RAM program computes both bounded passes, filling exact demand and completion bits and appending the child-before-parent source addresses to a contiguous numeric callback buffer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_e3.hex_c2.Def_DynApproxIdx_Main_MeasuredCompanionSweep

namespace DynApproxIdx.Main.NativeCompanionSchedule
open RangeTree.RAM MeasuredCompanionSweep MeasuredSpliceCompanion
open RangeTree.RAM.Expr (reg)
open SignatureArena (cell pointer)

/-- Registers 20--22 hold companion base C and the new interval bounds;
35 is the root, 36 the physical depth allowance, 38 the callback-buffer
base, and 39 its moving end. Slot 19 is the demand bit. Slot zero is the
completion bit published after the corresponding callbacks are replayed. -/
def ptr (x : Expr) := reg 20+32*x
def askCmd (x : Expr) := Cmd.ifLt x (reg 21) .skip (.store (ptr x+19) 1)
def growCmd := Cmd.ifLt 0 (cell 24 19)
  (.ifLt 0 (cell 23 0) (.seq (askCmd (cell 23 5)) (askCmd (cell 23 6))) .skip) .skip
def emitJob := Cmd.seq (.store (reg 39) (reg 23)) (.seq (.set 39 (reg 39+1)) (.store (reg 24) 1))
def active (child : ℕ) := Expr.load (ptr (cell 23 child))
def fillCmd := Cmd.ifLt 0 (cell 24 19) (.ifLt 0 (cell 24 0) .skip
  (.ifLt 0 (cell 23 0) (.ifLt 0 (active 5) (.ifLt 0 (active 6) emitJob .skip) .skip) emitJob)) .skip

def scanCmd (body : Cmd) := Cmd.seq (.set 23 (reg 21)) (.whileLt (reg 23) (reg 22)
  (.seq (.set 24 (ptr (reg 23))) (.seq body (.set 23 (reg 23+1)))))
def roundsCmd (limit : Expr) (body : Cmd) := Cmd.seq (.set 37 0) (.whileLt (reg 37) limit
  (.seq (scanCmd body) (.set 37 (reg 37+1))))
def program := Cmd.seq (askCmd (reg 35)) (.seq (roundsCmd (reg 36) growCmd) (roundsCmd (reg 36+1) fillCmd))

structure Layout where
  R : ℕ
  C : ℕ
  lo : ℕ
  hi : ℕ
  root : ℕ
  depthLimit : ℕ
  jobs : ℕ
  original : NatState
  reachable : Finset ℕ

def Valid (g : Layout) :=
  128 ≤ g.lo ∧ g.lo ≤ g.hi ∧ g.hi ≤ g.C ∧ base g.C g.hi+32 ≤ g.jobs ∧ g.jobs+(g.hi-g.lo)+1<g.R ∧
  g.depthLimit+1<g.R ∧ g.root∈g.reachable ∧
  g.original.mem 20=g.C ∧ g.original.mem 21=g.lo ∧ g.original.mem 22=g.hi ∧ g.original.mem 35=g.root ∧
  g.original.mem 36=g.depthLimit ∧ g.original.mem 38=g.jobs ∧
  ∀ p∈g.reachable,128 ≤ p ∧ p+13 ≤ g.hi ∧ (g.original.mem p=0 ∨ g.original.mem p=1 ∧
    g.original.mem (p+5)∈g.reachable ∧ g.original.mem (p+6)∈g.reachable)

def allowed (g : Layout) (i : ℕ) :=
  (i=23 ∨ i=24 ∨ i=37 ∨ i=39) ∨ (∃p,g.lo ≤ p ∧ p<g.hi ∧ (i=base g.C p ∨ i=base g.C p+19)) ∨
    g.jobs ≤ i ∧ i<g.jobs+(g.hi-g.lo)

def bit (a : Finset ℕ) (p : ℕ) : ℕ := if p∈a then 1 else 0
structure Image (g : Layout) (s : NatState) (a : Finset ℕ) (w : State) : Prop where
  input : s.input=g.original.input
  output : s.output=g.original.output
  keep : ∀j,¬allowed g j → s.mem j=g.original.mem j
  mark : ∀p,g.lo ≤ p → p<g.hi → s.mem (base g.C p+19)=bit a p
  flag : ∀p,p<g.hi → s.mem (base g.C p)=bit w.done p
  jobs : ∀j (hj : j<w.callsRev.length),s.mem (g.jobs+j)=w.callsRev.reverse[j]'(by simpa using hj)
  ending : s.mem 39=g.jobs+w.callsRev.length

def ValidJobs (g : Layout) (s : State) := s.callsRev.Nodup ∧ ∀p∈s.callsRev,p∈Finset.Ico g.lo g.hi ∧ p∈s.done
end DynApproxIdx.Main.NativeCompanionSchedule


