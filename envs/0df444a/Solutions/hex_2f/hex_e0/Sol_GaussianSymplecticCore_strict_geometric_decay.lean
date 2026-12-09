-- Prove2me | solution 1 for GaussianSymplecticCore.strict_geometric_decay
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:36:15.405116+00:00
-- url     : https://prove2.me/submissions/3caa0607-f8b3-4489-90af-4b8fde3aae92

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP
import Theorems.hex_50.hex_da.Thm_GaussianSymplecticCore_ipow_pos

open GaussianSymplecticCore

theorem solution (r q : Int) (hr : 0 < r) (hrq : r < q) (d : Nat) :
    ipow r (d + 1) < q * ipow r d ∧ ipow r (d + 1) < ipow q (d + 1) := by
  have hpos_r := ipow_pos hr d
  have hq : 0 < q := by omega
  have hstep : ipow r (d + 1) < q * ipow r d := by
    change r * ipow r d < q * ipow r d
    have hd : 0 < (q - r) * ipow r d := Int.mul_pos (by omega) hpos_r
    rw [Int.sub_mul] at hd; omega
  have hcum : ∀ k : Nat, ipow r (k + 1) < ipow q (k + 1) := by
    intro k
    induction k with
    | zero =>
      change r * 1 < q * 1
      simp only [Int.mul_one]
      exact hrq
    | succ k ih =>
      change r * ipow r (k + 1) < q * ipow q (k + 1)
      have h1 : r * ipow r (k + 1) < r * ipow q (k + 1) :=
        Int.mul_lt_mul_of_pos_left ih hr
      have hpos_q := ipow_pos hq (k + 1)
      have h2 : r * ipow q (k + 1) < q * ipow q (k + 1) := by
        have hd : 0 < (q - r) * ipow q (k + 1) := Int.mul_pos (by omega) hpos_q
        rw [Int.sub_mul] at hd; omega
      omega
  exact ⟨hstep, hcum d⟩
