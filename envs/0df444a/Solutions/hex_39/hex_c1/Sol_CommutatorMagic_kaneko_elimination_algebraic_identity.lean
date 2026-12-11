-- Prove2me | solution 1 for CommutatorMagic.kaneko_elimination_algebraic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:35:41.3251+00:00
-- url     : https://prove2.me/submissions/5da686d2-7c5b-4498-9ac4-2830eb3287fa

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (k c sp : Int) :
    (k + 1) * (k + c) * (2 * k + sp - 1) * (2 * k + sp)
    - (2 * c - sp + 2 * k) * (k + 1) * (k + c) * (2 * k + sp - 1)
    + 2 * k * (k + 1) * (k + c - 1) * (k + c)
    = 2 * (k + 1) * (k + c) * (k + sp - c) * (k + sp - 1) := by
  have hcore :
      (2 * k + sp - 1) * (2 * k + sp)
      - (2 * c - sp + 2 * k) * (2 * k + sp - 1)
      + 2 * k * (k + c - 1)
      = 2 * (k + sp - c) * (k + sp - 1) := by
    have t1 : (2 * c - sp + 2 * k) * (2 * k + sp - 1)
        = (2 * k + sp - 1) * (2 * c - sp + 2 * k) := Int.mul_comm _ _
    rw [t1, ← Int.mul_sub]
    have t2 : (2 * k + sp) - (2 * c - sp + 2 * k) = 2 * (sp - c) := by omega
    rw [t2]
    have hL1 : (2 * k + sp - 1) * (2 * (sp - c)) =
        2 * (2 * (k * sp) - 2 * (k * c) + sp * sp - sp * c - sp + c) := by
      have ha : (2 * k + sp - 1) * (2 * (sp - c)) = 2 * ((2 * k + sp - 1) * (sp - c)) := by ac_rfl
      rw [ha]
      apply congrArg (2 * ·)
      rw [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.add_mul]
      have b1 : (2 * k) * sp = 2 * (k * sp) := by ac_rfl
      have b2 : (2 * k) * c = 2 * (k * c) := by ac_rfl
      rw [b1, b2]; omega
    have hL2 : 2 * k * (k + c - 1) = 2 * (k * k + k * c - k) := by
      rw [Int.mul_assoc]
      apply congrArg (2 * ·)
      rw [Int.mul_sub, Int.mul_add]; omega
    have hR : 2 * (k + sp - c) * (k + sp - 1) =
        2 * (k * k + 2 * (k * sp) - k * c - k + sp * sp - sp * c - sp + c) := by
      rw [Int.mul_assoc]
      apply congrArg (2 * ·)
      rw [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul,
          Int.sub_mul, Int.add_mul, Int.sub_mul, Int.add_mul]
      have c1 : sp * k = k * sp := Int.mul_comm sp k
      have c2 : c * k = k * c := Int.mul_comm c k
      have c3 : c * sp = sp * c := Int.mul_comm c sp
      rw [c1, c2, c3]; omega
    rw [hL1, hL2, hR, ← Int.mul_add]
    apply congrArg (2 * ·)
    omega
  have p1 : (k + 1) * (k + c) * (2 * k + sp - 1) * (2 * k + sp)
      = ((k + 1) * (k + c)) * ((2 * k + sp - 1) * (2 * k + sp)) := by ac_rfl
  have p2 : (2 * c - sp + 2 * k) * (k + 1) * (k + c) * (2 * k + sp - 1)
      = ((k + 1) * (k + c)) * ((2 * c - sp + 2 * k) * (2 * k + sp - 1)) := by ac_rfl
  have p3 : 2 * k * (k + 1) * (k + c - 1) * (k + c)
      = ((k + 1) * (k + c)) * (2 * k * (k + c - 1)) := by ac_rfl
  have p4 : 2 * (k + 1) * (k + c) * (k + sp - c) * (k + sp - 1)
      = ((k + 1) * (k + c)) * (2 * (k + sp - c) * (k + sp - 1)) := by ac_rfl
  rw [p1, p2, p3, p4, ← Int.mul_sub, ← Int.mul_add, hcore]
