-- Prove2me | solution 1 for AbelianRamsey.Ur_delta_caseA_nonconst
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:26:18.388888+00:00
-- url     : https://prove2.me/submissions/eadab80a-f85e-44ac-8dd4-935179d6d130

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (r c : Nat) (hr : 4 ≤ r) (hc : c ≤ r - 2) :
    let P := (r - 1) * (r + 1)
    let t' := if c = 0 then r - 1 else c * r + (r - 1)
    t' < P ∧ t' % (r - 1) = c ∧
    (r - 1) * UrS r c + t' ≠ (r - 1) * UrS r t' + c := by
  intro P t
  have ht : t = c * r + (r - 1) := by unfold t; split <;> simp_all
  have hcr : c < r - 1 := by omega
  have ht0 : t < (r - 1) * r := by
    have h := Nat.mul_le_mul_right r (show c + 1 ≤ r - 1 by omega)
    rw [Nat.succ_mul] at h
    omega
  have h0 : (r - 1) * r < P := by
    unfold P
    rw [Nat.mul_succ]
    omega
  have htP : t < P := by omega
  have hct : c < t := by omega
  have hid : (r - 1) * c + c = c * r := by
    rw [← Nat.succ_mul, show (r - 1).succ = r by omega, Nat.mul_comm]
  have hm : t % (r - 1) = c := by
    have h : t = (r - 1) * (c + 1) + c := by rw [Nat.mul_succ]; omega
    rw [h, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hcr]
  have f (u : Nat) (hu : u < (r - 1) * r) : UrS r u = u / r := by
    have h : u < (r - 1) * (r + 1) := Nat.lt_trans hu h0
    simp [UrS, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, hu]
  have hc0 : UrS r c = 0 := by rw [f c (by omega), Nat.div_eq_of_lt (by omega)]
  have htc : UrS r t = c := by
    rw [f t ht0, ht, Nat.mul_comm c r, Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  refine ⟨htP, hm, ?_⟩
  rw [hc0, htc, Nat.mul_zero]
  omega
