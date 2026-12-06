-- Prove2me | Definitions.hex_bc.hex_af.Def_SscModeCursor
-- name    : SscModeCursor
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.763419+00:00
-- url     : https://prove2.me/theorems/bcaf2f14-e9fb-59cf-a8f9-c30571d87194
-- title:
--   Depth-first traversal of affordable mode words
-- statement:
--   The frontier transition visits exactly the feasible exponent prefixes and emits the ordered exponent lists.

import Definitions.hex_d6.hex_39.Def_SscModeEnumeration
import Mathlib.Logic.Function.Iterate

namespace Ssc.D1.ModeCursor

/-- A frontier entry of depth-first enumeration. The chosen prefix is kept in output order. -/
structure Task where
  tiers : List ℕ
  budget : ℕ
  chosen : List ℕ
  deriving DecidableEq

def initial (tiers : List ℕ) (budget : ℕ) : Task := ⟨tiers,budget,[]⟩
def child (tier : ℕ) (rest : List ℕ) (budget : ℕ) (chosen : List ℕ) (x : ℕ) : Task :=
  ⟨rest,budget-(tier+1)*x,chosen++[x]⟩
def children (tier : ℕ) (rest : List ℕ) (budget : ℕ) (chosen : List ℕ) :=
  (List.range (budget/(tier+1)+1)).map (child tier rest budget chosen)
def contribution (t : Task) := (exponentLists t.tiers t.budget).map (t.chosen ++ ·)
def pending (stack : List Task) := stack.flatMap contribution
def work (stack : List Task) := (stack.map (fun t=>prefixCount t.tiers t.budget)).sum

/-- Pop one prefix. A leaf emits exactly one tuple, and an internal prefix pushes its feasible children. -/
def step : List Task → Option (List ℕ) × List Task
  | [] => (none,[])
  | ⟨[],_,chosen⟩::tail => (some chosen,tail)
  | ⟨j::js,b,chosen⟩::tail => (none,children j js b chosen++tail)

theorem residual (t : Task) (ts : List Task) :
    (step (t::ts)).1.toList++pending (step (t::ts)).2=pending (t::ts) ∧
      work (step (t::ts)).2+1=work (t::ts) := by
  obtain ⟨tiers,b,pref⟩ := t
  cases tiers with
  | nil => simp [step,pending,contribution,exponentLists,work,prefixCount,Nat.add_comm]
  | cons j js =>
    constructor
    · simp only [step,Option.toList_none,List.nil_append,pending,List.flatMap_append,List.flatMap_cons]
      apply congrArg (· ++ ts.flatMap contribution)
      simp only [children,List.flatMap_map,contribution,child,exponentLists,List.map_flatMap,List.map_map]
      apply List.flatMap_congr; intro i _
      apply List.map_congr_left; intro xs _; simp [Function.comp_def,List.append_assoc]
    · simp [step,work,children,child,prefixCount,List.map_map,Function.comp_def]; omega

theorem headPositive (tiers : List ℕ) (b : ℕ) : 0<prefixCount tiers b := by cases tiers <;> simp [prefixCount] <;> omega

theorem exhausted (xs : List Task) : work xs=0 ↔ xs=[] := by
  cases xs with
  | nil => simp [work]
  | cons t ts =>
    have h := headPositive t.tiers t.budget
    simp only [work,List.map_cons,List.sum_cons,List.cons_ne_nil,iff_false]; omega

/-- Reference output of a stream of transitions. Its list is used only for the semantics. -/
def outputs : ℕ→List Task→List (List ℕ)
  | 0,_ => []
  | n+1,stack => (step stack).1.toList++outputs n (step stack).2

theorem allOutputs (n : ℕ) (stack : List Task) (eq : work stack=n) :
    outputs n stack=pending stack ∧ (fun s=> (step s).2)^[n] stack=[] := by
  induction n generalizing stack with
  | zero =>
    have h := (exhausted stack).mp eq; subst stack; exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases stack with
    | nil => simp [work] at eq
    | cons t ts =>
      obtain ⟨values,count⟩ := residual t ts
      have cnt : work (step (t::ts)).2=n := by omega
      obtain ⟨out,done_⟩ := ih _ cnt
      exact ⟨by rw [outputs,out,values],by simpa only [Function.iterate_succ_apply] using done_⟩

theorem stream (tiers : List ℕ) (b : ℕ) :
    let frontier := [initial tiers b]
    outputs (prefixCount tiers b) frontier=exponentLists tiers b := by
  dsimp only
  have h := (allOutputs (prefixCount tiers b) [initial tiers b] (by simp [work,initial])).1
  simpa [pending,contribution,initial] using h

end Ssc.D1.ModeCursor


