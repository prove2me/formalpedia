-- Prove2me | solution 2 for MatroidHStarCore.ulc_transfer_ratio_ineq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:41:40.368209+00:00
-- url     : https://prove2.me/submissions/3ed28ac8-f371-472d-aba1-ecd219cff767

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
import Theorems.hex_c1.hex_7a.Thm_MatroidHStarCore_int_sq_nonneg

open MatroidHStarCore

theorem solution
    (Ap Ac An Bp Bc Bn lam : Int)
    (hAp : 0 ≤ Ap) (hAc : 0 ≤ Ac) (hAn : 0 ≤ An)
    (hBn : 0 ≤ Bn) (hlam : 0 ≤ lam)
    (hAp_rem : 0 ≤ Ap - lam * Bp)
    (hratio : 2 * Bc * Ap ≤ Bp * Ac) :
    Ac * Ac * ((Ap - lam * Bp) * (An - lam * Bn)) ≤
    (Ac - lam * Bc) * (Ac - lam * Bc) * (Ap * An) := by
  have hid :
      (Ac - lam * Bc) * (Ac - lam * Bc) * (Ap * An) -
      Ac * Ac * ((Ap - lam * Bp) * (An - lam * Bn)) =
      An * Ac * lam * (Bp * Ac - 2 * Bc * Ap) +
      An * Ap * ((lam * Bc) * (lam * Bc)) +
      (Ac * Ac) * (lam * Bn) * (Ap - lam * Bp) := by
    have hL1 : (Ac - lam * Bc) * (Ac - lam * Bc) =
        Ac * Ac - 2 * (Ac * (lam * Bc)) + (lam * Bc) * (lam * Bc) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc : (lam * Bc) * Ac = Ac * (lam * Bc) := Int.mul_comm _ _
      rw [hc]
      omega
    have hL2 : (Ap - lam * Bp) * (An - lam * Bn) =
        Ap * An - (lam * Bp) * An - (Ap - lam * Bp) * (lam * Bn) := by
      rw [Int.mul_sub, Int.sub_mul]
    rw [hL1, hL2, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : (lam * Bc) * (lam * Bc) * (Ap * An) = An * Ap * ((lam * Bc) * (lam * Bc)) := by ac_rfl
    have t2 : Ac * Ac * ((Ap - lam * Bp) * (lam * Bn)) = (Ac * Ac) * (lam * Bn) * (Ap - lam * Bp) := by ac_rfl
    have ha : Ac * Ac * ((lam * Bp) * An) = An * Ac * lam * (Bp * Ac) := by ac_rfl
    have hb : 2 * (Ac * (lam * Bc)) * (Ap * An) = An * Ac * lam * (2 * Bc * Ap) := by ac_rfl
    have t3 : An * Ac * lam * (Bp * Ac - 2 * Bc * Ap) =
        An * Ac * lam * (Bp * Ac) - An * Ac * lam * (2 * Bc * Ap) := Int.mul_sub _ _ _
    rw [t1, t2, ha, hb, t3]
    omega
  have h1 : 0 ≤ An * Ac * lam * (Bp * Ac - 2 * Bc * Ap) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hAn hAc) hlam) (by omega)
  have h2 : 0 ≤ An * Ap * ((lam * Bc) * (lam * Bc)) :=
    Int.mul_nonneg (Int.mul_nonneg hAn hAp) (int_sq_nonneg (lam * Bc))
  have h3 : 0 ≤ (Ac * Ac) * (lam * Bn) * (Ap - lam * Bp) :=
    Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg Ac) (Int.mul_nonneg hlam hBn)) hAp_rem
  omega
