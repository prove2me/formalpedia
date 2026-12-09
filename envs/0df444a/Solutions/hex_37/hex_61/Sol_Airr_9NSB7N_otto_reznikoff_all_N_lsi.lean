-- Prove2me | solution 1 for Airr_9NSB7N.otto_reznikoff_all_N_lsi
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:06:07.421118+00:00
-- url     : https://prove2.me/submissions/6bc46799-513b-4e23-972b-794a032e62c2

import Theorems.hex_76.hex_e5.Thm_Airr_9NSB7N_my_mul_add_right
import Theorems.hex_69.hex_d4.Thm_Airr_9NSB7N_my_mul_assoc
import Theorems.hex_0b.hex_9e.Thm_Airr_9NSB7N_my_mul_lt_right
import Theorems.hex_88.hex_af.Thm_Airr_9NSB7N_my_pos_sub_one
import Theorems.hex_b2.hex_e4.Thm_Airr_9NSB7N_my_sub2_le_sub1

open Airr_9NSB7N

theorem solution
    (N k nbr k_num k_den : Nat)
    (hN : 2 <= N)
    (hkap : 2 * k_num * (k + nbr) < k_den) :
    2 * nbr * k_num * (N * N - 2) + 2 * k * k_num * (N * N - 1) < k_den * (N * N - 1) := by
  have hN2 : 4 <= N * N := Nat.mul_le_mul hN hN
  have hN2m1_pos : 0 < N * N - 1 := my_pos_sub_one hN2
  have hle_nm : N * N - 2 <= N * N - 1 := my_sub2_le_sub1 (N * N)
  have h1 : 2 * nbr * k_num * (N * N - 2) <= 2 * nbr * k_num * (N * N - 1) :=
    Nat.mul_le_mul_left (2 * nbr * k_num) hle_nm
  have h2 : 2 * nbr * k_num * (N * N - 2) + 2 * k * k_num * (N * N - 1)
          <= 2 * nbr * k_num * (N * N - 1) + 2 * k * k_num * (N * N - 1) :=
    Nat.add_le_add_right h1 (2 * k * k_num * (N * N - 1))
  have hcomb : 2 * nbr * k_num * (N * N - 1) + 2 * k * k_num * (N * N - 1)
             = (2 * k_num * (k + nbr)) * (N * N - 1) := by
    have ha : 2 * nbr * k_num = 2 * k_num * nbr :=
      Eq.trans (my_mul_assoc 2 nbr k_num)
        (Eq.trans (congrArg (fun x => 2 * x) (Nat.mul_comm nbr k_num)) (Eq.symm (my_mul_assoc 2 k_num nbr)))
    have hb : 2 * k * k_num = 2 * k_num * k :=
      Eq.trans (my_mul_assoc 2 k k_num)
        (Eq.trans (congrArg (fun x => 2 * x) (Nat.mul_comm k k_num)) (Eq.symm (my_mul_assoc 2 k_num k)))
    have hc : 2 * nbr * k_num + 2 * k * k_num = 2 * k_num * (k + nbr) := by
      have s1 : 2 * nbr * k_num + 2 * k * k_num = 2 * k_num * nbr + 2 * k_num * k :=
        Eq.trans (congrArg (fun x => x + 2 * k * k_num) ha) (congrArg (fun x => 2 * k_num * nbr + x) hb)
      have s2 : 2 * k_num * nbr + 2 * k_num * k = 2 * k_num * k + 2 * k_num * nbr :=
        Nat.add_comm (2 * k_num * nbr) (2 * k_num * k)
      have s3 : 2 * k_num * k + 2 * k_num * nbr = 2 * k_num * (k + nbr) :=
        Eq.symm (Nat.mul_add (2 * k_num) k nbr)
      exact Eq.trans s1 (Eq.trans s2 s3)
    exact Eq.trans (Eq.symm (my_mul_add_right (2 * nbr * k_num) (2 * k * k_num) (N * N - 1)))
      (congrArg (fun x => x * (N * N - 1)) hc)
  have h2' : 2 * nbr * k_num * (N * N - 2) + 2 * k * k_num * (N * N - 1)
           <= (2 * k_num * (k + nbr)) * (N * N - 1) :=
    Eq.subst (motive := fun z => 2 * nbr * k_num * (N * N - 2) + 2 * k * k_num * (N * N - 1) <= z) hcomb h2
  have hstrict : (2 * k_num * (k + nbr)) * (N * N - 1) < k_den * (N * N - 1) :=
    my_mul_lt_right hkap hN2m1_pos
  exact Nat.lt_of_le_of_lt h2' hstrict
