-- Prove2me | solution 1 for CernyMarkovCore.adjacent_swap_invariance_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:37:45.052297+00:00
-- url     : https://prove2.me/submissions/1e812fde-b836-4fc6-a7d9-415d1f72fbb9

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (U V p q : Int) :
    let Q := p + q
    (U - p) * (V + p) * Q + p * (U + q) * V
    = U * V * Q + p * (U - p) * (V + Q) := by
  dsimp only
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  -- Normalize every product to canonical left-associated order with variables sorted (U, V, p, q)
  have e1 : U * p * q = p * (U * q) := by
    rw [Int.mul_comm U p, Int.mul_assoc]
  have e2 : p * U * V = U * V * p := by
    rw [Int.mul_comm p U, Int.mul_assoc, Int.mul_comm p V, ← Int.mul_assoc]
  have e3 : p * q * V = V * p * q := by
    rw [Int.mul_comm (p * q) V, ← Int.mul_assoc]
  have e4 : p * U * p = U * p * p := by
    rw [Int.mul_comm p U]
  have e5 : p * U * q = U * p * q := by
    rw [Int.mul_comm p U]
  have e6 : p * p * V = V * p * p := by
    rw [Int.mul_comm (p * p) V, ← Int.mul_assoc]
  have e7 : p * V * p = V * p * p := by
    rw [Int.mul_comm p V]
  have e8 : p * V * q = V * p * q := by
    rw [Int.mul_comm p V]
  have e9 : p * p * p = p * p * p := rfl
  rw [e2, e3, e4, e5, e6, e7, e8]
  omega
