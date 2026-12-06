-- Prove2me | Definitions.hex_b4.hex_cb.Def_SscWordRepeat
-- name    : SscWordRepeat
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:07.475698+00:00
-- url     : https://prove2.me/theorems/b4cb3377-8d74-5772-882c-41512a8c92a7
-- title:
--   Counted Boolean-word loops
-- statement:
--   A loop consumes one counter bit per iteration, with separate simplification rules for an empty and a nonempty counter.

import Definitions.hex_50.hex_57.Def_SscWordRules

namespace Ssc.WordCode.Proc

def Preserves {v} (p : Proc v) (j : Fin v) := ∀ s, p.result s j=s j

theorem keeps_skip {v} (j : Fin v) : Preserves skip j := fun _=>rfl
theorem keeps_tail {v} {i j : Fin v} (h : j≠i) : Preserves (tail i) j :=
  fun s => Function.update_of_ne h _ _
theorem keeps_clear {v} {i j : Fin v} (h : j≠i) : Preserves (clear i) j :=
  fun s => Function.update_of_ne h _ _
theorem keeps_push {v} {i j : Fin v} (h : j≠i) (x : Bool) : Preserves (push i x) j :=
  fun s => Function.update_of_ne h _ _
theorem keeps_assign {v} {a j : Fin v} (h : j≠a) (b : Fin v) : Preserves (assign a b) j :=
  fun s => Function.update_of_ne h _ _
theorem keeps_append {v} {a j : Fin v} (h : j≠a) (b : Fin v) : Preserves (append a b) j :=
  fun s => Function.update_of_ne h _ _
theorem keeps_then {v} {a b : Proc v} {j : Fin v} (ha : Preserves a j) (hb : Preserves b j) :
    Preserves (thenDo a b) j := fun s => (hb (a.result s)).trans (ha s)
theorem keeps_branch {v} {i j : Fin v} {e z o : Proc v}
    (he : Preserves e j) (hz : Preserves z j) (ho : Preserves o j) : Preserves (branch i e z o) j := by
  intro s
  cases h : s i with
  | nil => simpa [h,choose] using he s
  | cons b xs => cases b <;> simp [h,choose,hz s,ho s]

theorem keeps_while {v} {i j : Fin v} {p : Proc v} {m : Store v→ℕ}
    {less : ∀ s, s i≠[] → m (p.result s)<m s} (hp : Preserves p j) : Preserves (whileNonempty i p m less) j := by
  intro s
  change loopResult i p (m s) s j=s j
  generalize m s = n
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [loopResult]
    split
    · rfl
    · exact (ih (p.result s)).trans (hp s)

def countDown {v} (count : Fin v) (body : Proc v) (keep : Preserves body count) : Proc v :=
  whileNonempty count (thenDo (tail count) body) (fun s => (s count).length) (by
    intro s h
    rw [seq_result,keep,tail_result,Function.update_self]
    cases e : s count <;> simp_all)

theorem repeat_empty {v} (count : Fin v) (body : Proc v) (keep : Preserves body count) (s : Store v)
    (done_ : s count=[]) : (countDown count body keep).result s=s ∧ (countDown count body keep).bound s=3 :=
  while_empty _ _ _ _ _ done_

theorem repeat_step {v} (count : Fin v) (body : Proc v) (keep : Preserves body count)
    (s : Store v) (bit : Bool) (xs : List Bool) (front : s count=bit::xs) :
    let after := body.result (Function.update s count xs)
    (countDown count body keep).result s=(countDown count body keep).result after ∧
    (countDown count body keep).bound s=body.bound (Function.update s count xs)+5+(countDown count body keep).bound after := by
  dsimp only
  have pair := while_step count (thenDo (tail count) body) (fun s => (s count).length)
    (show ∀ s, s count≠[] → (((tail count).thenDo body).result s count).length<(s count).length from
      by intro a h; rw [seq_result,keep,tail_result,Function.update_self]; cases e : a count <;> simp_all)
    s (by simp [front])
  change (countDown count body keep).result _=(countDown count body keep).result _ ∧
    (countDown count body keep).bound _=_+3+(countDown count body keep).bound _ at pair
  simp only [seq_result,seq_bound,tail_result,tail_bound,front,List.tail_cons] at pair
  refine ⟨pair.1,?_⟩
  omega

theorem repeat_preserves {v} {count j : Fin v} {b : Proc v} (hb : Preserves b count)
    (distinct : j≠count) (hj : Preserves b j) : Preserves (countDown count b hb) j :=
  keeps_while (keeps_then (keeps_tail distinct) hj)

end Ssc.WordCode.Proc


