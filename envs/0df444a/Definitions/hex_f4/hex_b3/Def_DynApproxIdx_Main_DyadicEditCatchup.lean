-- Prove2me | Definitions.hex_f4.hex_b3.Def_DynApproxIdx_Main_DyadicEditCatchup
-- name    : DynApproxIdx_Main_DyadicEditCatchup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:48:37.121994+00:00
-- url     : https://prove2.me/theorems/f4b3b972-5b46-5d5e-a13c-078fcbb59f78
-- title:
--   Catch up a frozen dictionary on chronological coordinate edits
-- statement:
--   A frozen build records every coordinate edit while it runs, then applies two queued edit events per service tick until it reaches the live text version.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Mathlib
import Definitions.hex_55.hex_8a.Def_DynApproxIdx_Main_FrozenAnchorBlocks

namespace DynApproxIdx.Main.DyadicEditCatchup

structure State (α β : Type) where
  current : β
  pending : List α

def queued {α : Type} (pending : List α) (incoming : Option α) := pending++incoming.toList
def record {α β : Type} (s : State α β) (incoming : Option α) : State α β :=
  {s with pending:=queued s.pending incoming}
def visible {α β : Type} (applyEdit : β → α → β) (s : State α β) :=
  s.pending.foldl applyEdit s.current
def serve {α β : Type} (applyEdit : β → α → β) (s : State α β) (incoming : Option α) : State α β :=
  let work:=queued s.pending incoming
  ⟨(work.take 2).foldl applyEdit s.current,work.drop 2⟩
def follow {α β : Type} (applyEdit : β → α → β) (s : β) (incoming : List (Option α)) :=
  incoming.foldl (fun u x=>x.toList.foldl applyEdit u) s

/-- A frozen index's replay needs the original changed centers and the shift in
their chronological text version. The pair is one event, with retirements
before the shift. -/
structure Edit where
  lost : List ℕ
  shift : Bool × ℕ
def apply (b : FrozenAnchorBlocks.Block) (e : Edit) : FrozenAnchorBlocks.Block :=
  (FrozenAnchorBlocks.advance b e.lost [e.shift]).block

def Spec : Prop :=
  (∀ (α β : Type) (runEdit : β → α → β) (s : State α β) (incoming : List (Option α)),
    let built:=incoming.foldl record s
    built.current=s.current ∧ built.pending.length ≤ s.pending.length+incoming.length ∧
    visible runEdit built=follow runEdit (visible runEdit s) incoming) ∧
  (∀ (α β : Type) (runEdit : β → α → β) (s : State α β) (new : Option α),
    visible runEdit (serve runEdit s new)=new.toList.foldl runEdit (visible runEdit s) ∧
    (serve runEdit s new).pending.length ≤ s.pending.length-1) ∧
  ∀ (α β : Type) (runEdit : β → α → β) (s : State α β) (incoming : List (Option α)),
    let repaired:=incoming.foldl (serve runEdit) s
    repaired.pending.length ≤ s.pending.length-incoming.length ∧
    visible runEdit repaired=follow runEdit (visible runEdit s) incoming ∧
    (s.pending.length ≤ incoming.length → repaired.pending=[] ∧ repaired.current=follow runEdit (visible runEdit s) incoming)
end DynApproxIdx.Main.DyadicEditCatchup


