-- Prove2me | solution 1 for MatroidHStarCore.ulc_transfer_ratio_ineq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:38:06.770605+00:00
-- url     : https://prove2.me/submissions/5595bcc5-2cf1-4f46-a731-c7455e3646d0

import Mathlib
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution
    (Ap Ac An Bp Bc Bn lam : Int)
    (hAp : 0 ≤ Ap) (hAc : 0 ≤ Ac) (hAn : 0 ≤ An)
    (hBn : 0 ≤ Bn) (hlam : 0 ≤ lam)
    (hAp_rem : 0 ≤ Ap - lam * Bp)
    (hratio : 2 * Bc * Ap ≤ Bp * Ac) :
    Ac * Ac * ((Ap - lam * Bp) * (An - lam * Bn)) ≤
    (Ac - lam * Bc) * (Ac - lam * Bc) * (Ap * An) := by
  have h1 : Ac * Ac * (Ap - lam * Bp) ≤ (Ac - lam * Bc) * (Ac - lam * Bc) * Ap := by
    have := mul_le_mul_of_nonneg_left hratio (mul_nonneg hlam hAc)
    nlinarith [mul_nonneg (mul_nonneg hlam hlam) (mul_nonneg (mul_self_nonneg Bc) hAp)]
  have h2 : Ac * Ac * ((Ap - lam * Bp) * (An - lam * Bn)) ≤ Ac * Ac * (Ap - lam * Bp) * An := by
    have : 0 ≤ Ac * Ac * (Ap - lam * Bp) * (lam * Bn) := by positivity
    nlinarith
  calc _ ≤ Ac * Ac * (Ap - lam * Bp) * An := h2
    _ ≤ (Ac - lam * Bc) * (Ac - lam * Bc) * Ap * An := mul_le_mul_of_nonneg_right h1 hAn
    _ = _ := by ring
