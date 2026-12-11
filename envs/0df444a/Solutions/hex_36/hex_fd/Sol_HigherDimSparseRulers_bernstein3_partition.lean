-- Prove2me | solution 1 for HigherDimSparseRulers.bernstein3_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:43:15.494295+00:00
-- url     : https://prove2.me/submissions/5151a7a2-4820-44c7-b77e-1e048d171495

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (q p : Nat) (hp : p ≤ q) :
    (q - p) * (q - p) * (q - p) +
    3 * p * (q - p) * (q - p) +
    3 * p * p * (q - p) +
    p * p * p = q * q * q := by
  have expand : ∀ a : Nat,
      a * a * a + 3 * p * a * a + 3 * p * p * a + p * p * p =
      (a + p) * (a + p) * (a + p) := by
    intro a
    simp only [Nat.mul_add, Nat.add_mul]
    have h1 : a * p * a = p * a * a := by rw [Nat.mul_comm a p]
    have h2 : a * a * p = p * a * a := by rw [Nat.mul_comm (a * a) p, ← Nat.mul_assoc]
    have h3 : a * p * p = p * p * a := by
      rw [Nat.mul_comm a p, Nat.mul_assoc, Nat.mul_comm a p, ← Nat.mul_assoc]
    have h4 : p * a * p = p * p * a := by
      rw [Nat.mul_assoc, Nat.mul_comm a p, ← Nat.mul_assoc]
    have h5 : 3 * p * a * a = 3 * (p * a * a) := by
      rw [Nat.mul_assoc 3 p a, Nat.mul_assoc 3 (p * a) a]
    have h6 : 3 * p * p * a = 3 * (p * p * a) := by
      rw [Nat.mul_assoc 3 p p, Nat.mul_assoc 3 (p * p) a]
    rw [h1, h2, h3, h4, h5, h6]
    omega
  rw [expand (q - p), Nat.sub_add_cancel hp]
