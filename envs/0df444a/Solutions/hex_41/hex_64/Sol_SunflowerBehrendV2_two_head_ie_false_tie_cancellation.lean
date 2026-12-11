-- Prove2me | solution 1 for SunflowerBehrendV2.two_head_ie_false_tie_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:58:50.655203+00:00
-- url     : https://prove2.me/submissions/0921e53d-2946-4a4c-8abf-da76022db5fa

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Basic
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {α β : Type}
    (I0 : List α) (I1 : List β) (isTrue0 : α → Bool) (isTrue1 : β → Bool) :
    let n0 := I0.length
    let n1 := I1.length
    let t0 := (I0.filter isTrue0).length
    let f0 := (I0.filter (fun x => !isTrue0 x)).length
    let t1 := (I1.filter isTrue1).length
    let f1 := (I1.filter (fun y => !isTrue1 y)).length
    t0 + f0 = n0 ∧ t1 + f1 = n1 ∧
    n0 * n1 = f0 * f1 + t0 * n1 + f0 * t1 ∧
    n0 * n1 - f0 * f1 = t0 * n1 + f0 * t1 ∧
    (n0 * n1 - f0 * f1) + t0 * t1 = t0 * n1 + n0 * t1 := by
  intro n0 n1 t0 f0 t1 f1
  have h0 : t0 + f0 = n0 := by
    simp only [t0, f0, n0]
    have := List.length_eq_length_filter_add (l := I0) isTrue0
    omega
  have h1 : t1 + f1 = n1 := by
    simp only [t1, f1, n1]
    have := List.length_eq_length_filter_add (l := I1) isTrue1
    omega
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · rw [← h0, ← h1]; ring
  · have : n0 * n1 = f0 * f1 + (t0 * n1 + f0 * t1) := by rw [← h0, ← h1]; ring
    omega
  · have : n0 * n1 = f0 * f1 + (t0 * n1 + f0 * t1) := by rw [← h0, ← h1]; ring
    have h2 : n0 * n1 - f0 * f1 = t0 * n1 + f0 * t1 := by omega
    rw [h2]
    have : n0 = t0 + f0 := h0.symm
    rw [this]; ring
