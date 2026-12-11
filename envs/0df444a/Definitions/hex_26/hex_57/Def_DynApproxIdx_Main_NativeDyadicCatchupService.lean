-- Prove2me | Definitions.hex_26.hex_57.Def_DynApproxIdx_Main_NativeDyadicCatchupService
-- name    : DynApproxIdx_Main_NativeDyadicCatchupService
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:49:51.777031+00:00
-- url     : https://prove2.me/theorems/26576b30-35d8-5df9-824f-4342e0490811
-- title:
--   Replay two queued frozen-dictionary edit records
-- statement:
--   A fixed native fragment consumes the oldest two saved events, or all remaining events if fewer exist.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame
import Definitions.hex_f4.hex_b3.Def_DynApproxIdx_Main_DyadicEditCatchup

namespace DynApproxIdx.Main.NativeDyadicCatchupService
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def fetch := NativeErrataCallFrame.restore 0 [38,39]
def pop := Cmd.seq (.set 40 (.load (reg 38))) (.store (reg 63) (reg 38+1))
def one (replay : Cmd) := Cmd.seq fetch (.ifLt (reg 38) (reg 39) (.seq pop replay) .skip)
def program (replay : Cmd) := Cmd.seq (one replay) (one replay)

structure Queue (R f head : ℕ) (events : List ℕ) (s : NatState) : Prop where
  range : 128 ≤ f ∧ f+2 ≤ head ∧ head+events.length < R
  fields : s.mem 63=f ∧ s.mem f=head ∧ s.mem (f+1)=head+events.length
  data : wordsAt s.mem head events
  bounds : ∀j∈events,j < R

structure Ready {β : Type} (R f rate : ℕ) (replay : Cmd)
    (applyEdit : β → ℕ → β) (I : β → NatState → Prop) : Prop where
  stable : ∀x s u,I x s → u.input=s.input → u.output=s.output →
    (∀j,j∉([38,39,40,f] : List ℕ) → u.mem j=s.mem j) → I x u
  replayReady : ∀x h entry es s,I x s → Queue R f h es s → s.mem 40=entry → entry<R →
    ∃ (cost : ℕ) (d : NatState),cost ≤ rate ∧ BEval R replay s cost d ∧
      I (applyEdit x entry) d ∧ Queue R f h es d ∧ d.input=s.input ∧ d.output=s.output

def Part : Prop :=
  ∀ (β : Type) (R f rate head : ℕ) (replay : Cmd) (applyEdit : β → ℕ → β) (I : β → NatState → Prop)
    (events : List ℕ) (x : β) (s : NatState),
    Ready R f rate replay applyEdit I → Queue R f head events s → I x s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ rate+5 ∧ BEval R (one replay) s cost d ∧
      I ((events.take 1).foldl applyEdit x) d ∧ Queue R f (head+min 1 events.length) (events.drop 1) d ∧
      d.input=s.input ∧ d.output=s.output

def Spec : Prop :=
  (∀ (β : Type) (R f rate head : ℕ) (replay : Cmd) (applyEdit : β → ℕ → β) (I : β → NatState → Prop)
    (events : List ℕ) (x : β) (s : NatState),
    Ready R f rate replay applyEdit I → Queue R f head events s → I x s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 2*(rate+5) ∧ BEval R (program replay) s cost d ∧
      I ((events.take 2).foldl applyEdit x) d ∧ Queue R f (head+min 2 events.length) (events.drop 2) d ∧
      d.input=s.input ∧ d.output=s.output) ∧ ∀replay,replay.room → (program replay).room
end DynApproxIdx.Main.NativeDyadicCatchupService


