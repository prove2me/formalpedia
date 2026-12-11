-- Prove2me | Definitions.hex_07.hex_4e.Def_DynApproxIdx_Main_NativeDyadicEditTick
-- name    : DynApproxIdx_Main_NativeDyadicEditTick
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:27:46.381544+00:00
-- url     : https://prove2.me/theorems/074e0f03-ac62-5268-affd-08ec7c0be093
-- title:
--   Append a chronological edit and service the dyadic replay queue
-- statement:
--   The actual RAM fragment installs an optional edit then services two records in queue order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_26.hex_57.Def_DynApproxIdx_Main_NativeDyadicCatchupService

namespace DynApproxIdx.Main.NativeDyadicEditTick
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeDyadicCatchupService (Queue Ready)
open DyadicEditCatchup (State queued serve)

def appendOne := Cmd.seq (.set 39 (.load (reg 63+1)))
  (.seq (.store (reg 39) (reg 41)) (.store (reg 63+1) (reg 39+1)))
def append := Cmd.ifLt 0 (reg 41) appendOne .skip
def program (replay : Cmd) := Cmd.seq append (NativeDyadicCatchupService.program replay)

def Valid (R f head : ℕ) (events : List ℕ) (fresh : Option ℕ) (s : NatState) : Prop :=
  Queue R f head events s ∧ head+(queued events fresh).length < R ∧
  s.mem 41=fresh.getD 0 ∧ ∀v∈fresh.toList,0 < v ∧ v < R

def Spec : Prop :=
  (∀ (R f head : ℕ) (events : List ℕ) (fresh : Option ℕ) (s : NatState),Valid R f head events fresh s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 4 ∧ BEval R append s cost d ∧
      Queue R f head (queued events fresh) d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉([39,f+1,head+events.length] : List ℕ) → d.mem i=s.mem i) ∧
  (∀ (β : Type) (R f rate head : ℕ) (replay : Cmd) (applyEdit : β → ℕ → β) (I : β → NatState → Prop)
    (state : State ℕ β) (fresh : Option ℕ) (s : NatState),Valid R f head state.pending fresh s →
    Ready R f rate replay applyEdit I → I state.current s →
    (∀u,Queue R f head (queued state.pending fresh) u → u.input=s.input → u.output=s.output →
      (∀i,i∉([39,f+1,head+state.pending.length] : List ℕ) → u.mem i=s.mem i) → I state.current u) →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 4+2*(rate+5) ∧ BEval R (program replay) s cost d ∧
      let result:=serve applyEdit state fresh
      I result.current d ∧ Queue R f (head+min 2 (queued state.pending fresh).length) result.pending d ∧
      d.input=s.input ∧ d.output=s.output) ∧
  ∀replay,replay.room → (program replay).room
end DynApproxIdx.Main.NativeDyadicEditTick


