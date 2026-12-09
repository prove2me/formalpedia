-- Prove2me | Definitions.hex_df.hex_2a.Def_DynApproxIdx_Main_NativeCompanionReplay
-- name    : DynApproxIdx_Main_NativeCompanionReplay
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:21:23.662614+00:00
-- url     : https://prove2.me/theorems/df2a5a22-4c33-5abc-b9c1-1dad741d6850
-- title:
--   Physical reconstruction of both measured companion layouts after a persistent splice
-- statement:
--   For a 13-word source arena, every fresh source record has a companion storing its row and raw-letter measures, its boundary ranks, and its compression endpoints. A fixed word-RAM computes the pending records, reads each emitted address and writes all eighteen data words from the source leaf or the two completed children.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_fa.hex_73.Def_DynApproxIdx_Main_NativeCompanionSchedule
import Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo

namespace DynApproxIdx.Main.NativeCompanionReplay
open MeasuredSpliceCompanion NativeCompanionSchedule MeasuredCompanionSweep RangeTree.RAM
open SignatureArena (Bin cell)
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (Pass)

def labelAllowed : OrderedNameTable.Key→Prop | .letter _=>False | _=>True
def permitted : Bin→Prop
  | .tip k _=>labelAllowed k
  | .fork _ a b=>permitted a ∧ permitted b

def summary (mode : Pass) : Bin→NativeParseInfo.Summary
  | .tip k id=>let n:=decode k;NativeParseInfo.leaf id (n.1*n.2) ((NativeOrderedLookup.parts k).1-1)
  | .fork _ a b=>NativeParseInfo.combine mode (summary mode a) (summary mode b)

def localData (mode : Pass) (g : Layout) (m : ℕ→ℕ) (p : ℕ) (t : Bin) :=
  record m (viewPtr g.C p) (viewPtr g.C (g.original.mem (p+5))) (viewPtr g.C (g.original.mem (p+6))) (weighted t) ∧
  NativeParseInfo.stored m (base g.C p) (summary mode t)
def children (m : ℕ→ℕ) (p : ℕ) (done : Finset ℕ) : Bin→Prop
  | .tip ..=>True | .fork ..=>m (p+5)∈done ∧ m (p+6)∈done
def cache (mode : Pass) (B : ℕ) (g : Layout) (m : ℕ→ℕ) (done : Finset ℕ) :=
  ∀p∈done,∀t,SignatureArena.placed B g.R g.hi g.original.mem p t →
    localData mode g m p t ∧ children g.original.mem p done t

def complete (B : ℕ) (g : Layout) :=
  ∀p∈g.reachable,∃t,SignatureArena.placed B g.R g.hi g.original.mem p t ∧ permitted t ∧
    ∀dim,MeasuredAnchorRAMLookup.weight dim (weighted t)<g.R

def parentCmd (mode : Pass) := Cmd.seq (.set 25 (ptr (cell 23 5))) (.seq (.set 26 (ptr (cell 23 6)))
  (.seq MeasuredSpliceCompanion.forkCmd (NativeParseInfo.parentCmd mode)))
def leafCmd := Cmd.seq MeasuredSpliceCompanion.leafCmd NativeParseInfo.leafCmd
def single (mode : Pass) := Cmd.seq (.set 23 (.load (reg 40))) (.seq (.set 24 (ptr (reg 23)))
  (.seq (.ifLt 0 (cell 23 0) (parentCmd mode) leafCmd) (.set 40 (reg 40+1))))
def replay (mode : Pass) := Cmd.seq (.set 40 (reg 38)) (.whileLt (reg 40) (reg 39) (single mode))
def program (mode : Pass) := Cmd.seq NativeCompanionSchedule.program (replay mode)

/-- Outside the replay work registers and the 18 data words of each
fresh companion, callback replay preserves memory, including the callback
buffer and the status bits written by the preceding scheduler. -/
def writes (g : Layout) (i : ℕ) :=
  (7 ≤ i ∧ i ≤ 15) ∨ (23 ≤ i ∧ i ≤ 26) ∨ i=40 ∨ ∃p,g.lo ≤ p ∧ p<g.hi ∧ base g.C p+1 ≤ i ∧ i<base g.C p+19

def frame (g : Layout) (s d : NatState) := d.input=s.input ∧ d.output=s.output ∧ ∀j,¬writes g j → d.mem j=s.mem j
def budget (g : Layout) := (2*g.depthLimit+1)*(11*(g.hi-g.lo)+4)+48*(g.hi-g.lo)+8

/-- Both companion layouts are materialized at physical addresses. The
completion flags and all earlier source records survive the replay. -/
def finished (mode : Pass) (B : ℕ) (g : Layout) (old : Finset ℕ) (t : Bin) (m : ℕ→ℕ) :=
  let x:=repair g.original.mem g.lo g.hi g.root g.depthLimit old
  g.root∈x.done ∧ cache mode B g m x.done ∧
  MeasuredAnchorRAMLookup.stored g.R m (viewPtr g.C g.root) (weighted t) ∧
  NativeParseInfo.stored m (base g.C g.root) (summary mode t) ∧
  (∀p,p<g.hi → m (base g.C p)=bit x.done p) ∧
  m 39=g.jobs+x.callsRev.length ∧ m 40=m 39 ∧
  (∀j,128 ≤ j → j<g.hi → m j=g.original.mem j)

end DynApproxIdx.Main.NativeCompanionReplay


