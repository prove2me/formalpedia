-- Prove2me | Definitions.hex_b9.hex_03.Def_SscModeTrace
-- name    : SscModeTrace
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:39.863326+00:00
-- url     : https://prove2.me/theorems/b903f289-ed95-5f28-bcfb-8959b3e39b00
-- title:
--   Traversal of the mode cursor
-- statement:
--   Execute the cursor through all feasible prefixes with the correct accumulator and transition count.

import Definitions.hex_8b.hex_64.Def_SscGroupTrace
import Definitions.hex_17.hex_70.Def_SscModeCursorBudget

namespace Ssc.D1.ModeTrace

open WordCode WordFunction WordRecords NodeStore NodeFrame NodeMoves ModeCursor
abbrev digits := ModeCursorTape.nums

def term (x : Parameters) (N : Node) (t : ℕ) (child : List ℕ→Fin 64→Word) (xs : List ℕ) :=
  GroupTrace.partialProduct (multiply x N t) (child xs) (seed x N t (digits xs)) 64

def addTerm (x : Parameters) (N : Node) (t : ℕ) (child : List ℕ→Fin 64→Word) (sum : Word) (xs : List ℕ) :=
  accumulate x N t sum (term x N t child xs)

private theorem frontHead (s : List Task) : start (ModeCursorTape.advance (ModeCursorTape.frontier s))=ModeCursorTape.emitted (step s).1 := by
  rw [ModeCursorTape.correct,ModeCursorTape.result,(split ..).1]

private theorem frontTail (s : List Task) : rest (ModeCursorTape.advance (ModeCursorTape.frontier s))=ModeCursorTape.frontier (step s).2 := by
  rw [ModeCursorTape.correct,ModeCursorTape.result,(split ..).2]

private theorem present (a : Task) (s : List Task) : (ModeCursorTape.frontier (a::s)).length≠0 := ModeCursorTape.nonempty _ _

set_option maxRecDepth 7000

theorem sweep (alu : BinaryMagnitude.Sound) (x : Parameters) (B : ℕ) (native : Word→Word→Prop)
    (N : Node) (t j : ℕ) (rows pairs trail : Word) (child : List ℕ→Fin 64→Word)
    (m d b price : ℕ) (good : Word→Prop) (allowed : List ℕ→Prop)
    (small : ∀ sum tasks,good sum → Valid m d b tasks →
      (state (modes N t j rows pairs sum (ModeCursorTape.frontier tasks)) trail).length≤B)
    (closed : ∀sum xs,good sum → allowed xs → good (addTerm x N t child sum xs))
    (groupsRun : ∀ sum tasks xs,good sum → Valid m d b tasks → allowed xs →
      let digits := ModeCursorTape.nums xs
      let q := ModeCursorTape.frontier tasks
      path alu x B native (state (groups N t j rows pairs sum q digits 0 (seed x N t digits)) trail)
        (state (modes N t j rows pairs (addTerm x N t child sum xs) q) trail) price)
    (tasks : List Task) (sum : Word) (safe : good sum) (fit : Valid m d b tasks)
    (subset : ∀xs∈pending tasks,allowed xs) :
    path alu x B native (state (modes N t j rows pairs sum (ModeCursorTape.frontier tasks)) trail)
      (state (modes N t j rows pairs ((pending tasks).foldl (addTerm x N t child) sum) []) trail)
      (work tasks*(1+price)) := by
  generalize epoch : work tasks=n
  induction n using Nat.strong_induction_on generalizing tasks sum with
  | h n ih =>
    cases tasks with
    | nil =>
      have e : n=0 := epoch.symm
      subst n
      simpa only [work,ModeCursorTape.frontier,WordRecords.stream,List.map_nil,List.foldr_nil,List.sum_nil,Nat.zero_mul,ModeCursor.pending,List.flatMap_nil,List.foldl_nil] using
        (stay (alu:=alu) (x:=x) (B:=B) (native:=native) (state (modes N t j rows pairs sum []) trail))
    | cons a rest =>
      let next := (step (a::rest)).2
      obtain ⟨out,time_⟩ := residual a rest
      have eq : work next+1=n := time_.trans epoch
      have less : work next<n := by omega
      have room := small sum (a::rest) safe fit
      have valid : Valid m d b next := advanceValid _ fit
      have tail : ∀ys∈pending next,allowed ys := by
        intro ys hy; apply subset; rw [←out]; exact List.mem_append_right _ hy
      have changed := frontTail (a::rest)
      cases hit : (step (a::rest)).1 with
      | none =>
        have no := frontHead (a::rest)
        rw [hit] at no
        have call := NodeCommands.advanceMode alu x N t j rows pairs sum (ModeCursorTape.frontier (a::rest)) (present a rest)
          (by rw [no]; rfl)
        rw [changed] at call
        have first := @NodeMoves.again alu x B native _ _ trail room call
        have after_ := ih (work next) less next sum safe valid tail rfl
        have same : pending next=pending (a::rest) := by simpa only [hit,Option.toList_none,List.nil_append] using out
        rw [←same,←eq,Nat.succ_mul]
        exact weaken (chain first after_) (by omega)
      | some xs =>
        have yes := frontHead (a::rest)
        rw [hit] at yes
        have emits : (start (ModeCursorTape.advance (ModeCursorTape.frontier (a::rest)))).length≠0 := by
          rw [yes]; exact Nat.succ_ne_zero _
        have call := NodeCommands.emitMode alu x N t j rows pairs sum (ModeCursorTape.frontier (a::rest)) (present a rest) emits
        dsimp only at call
        rw [changed,yes] at call
        have first := @NodeMoves.again alu x B native _ _ trail room call
        have same : xs::pending next=pending (a::rest) := by simpa only [hit,Option.toList_some,List.cons_append,List.nil_append] using out
        have admitted := subset xs (same ▸ List.mem_cons_self)
        have group := groupsRun sum next xs safe valid admitted
        have after_ := ih (work next) less next (addTerm x N t child sum xs) (closed sum xs safe admitted) valid tail rfl
        rw [←same,List.foldl_cons,←eq,Nat.succ_mul]
        exact weaken (chain (chain first group) after_) (by omega)

end Ssc.D1.ModeTrace


