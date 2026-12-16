-- Prove2me | solution 1 for DynStrings.Supplement.native_active_gap_resize_resident
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-16T16:16:30.174084+00:00
-- url     : https://prove2.me/submissions/37f60ae6-1312-4493-bf43-ed50978f1c09

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

open DynStrings.Supplement
open scoped BigOperators

theorem solution {w : ℕ} (m : Mem w)
    {record descriptor active reserve live frozen copied visits : ℕ}
    {R D P Q : Block w}
    (recordOutside : record ∉ ({descriptor, active, reserve} : Finset ℕ))
    (descriptorOutside : descriptor ∉ ({active, reserve} : Finset ℕ))
    (activeOutside : active ≠ reserve)
    (recordAt : m.heap record = some R) (descriptorAt : m.heap descriptor = some D)
    (activeAt : m.heap active = some P) (reserveAt : m.heap reserve = some Q)
    (recordOwned : R.callerOwned = false) (descriptorOwned : D.callerOwned = false)
    (activeOwned : P.callerOwned = false) (reserveOwned : Q.callerOwned = false)
    (recordSize : R.size = 4) (descriptorSize : D.size = 4)
    (pageSize : P.size + Q.size ≤ 20 * (frozen + 1))
    (calendar : copied = min frozen (2 * visits))
    (pending : copied < frozen) (occupancy : frozen ≤ live + visits) :
    (∑ a ∈ ({record, descriptor, active, reserve} : Finset ℕ),
      match m.heap a with
      | none => 0
      | some B => if B.callerOwned then 0 else B.size + 1) ≤ 52 * live := by
  rw [Finset.sum_insert recordOutside, Finset.sum_insert descriptorOutside,
    Finset.sum_insert (by simpa using activeOutside), Finset.sum_singleton]
  simp only [recordAt, descriptorAt, activeAt, reserveAt, recordOwned, descriptorOwned,
    activeOwned, reserveOwned, recordSize, descriptorSize, Bool.false_eq_true, if_false]
  change 5 + (5 + ((P.size + 1) + (Q.size + 1))) ≤ 52 * live
  have beforeDeadline : 2 * visits < frozen := by rw [calendar] at pending; omega
  have livePositive : 0 < live := by omega
  omega
