-- Prove2me | solution 1 for SchattenCrouzeix.hyperbola_positivity_factors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:47:01.758105+00:00
-- url     : https://prove2.me/submissions/bff8bc89-80d8-4663-b1f6-b6bda130bfaa

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9
import Theorems.hex_ce.hex_33.Thm_SchattenCrouzeix_int_mul_pos

open SchattenCrouzeix

theorem solution (rn rd Rn Rd : Int)
    (hrd : 0 < rd) (hRd : 0 < Rd) (hrn : 0 < rn) (hlam : rd * Rd < rn * Rn) :
    0 < rn * (Rn * Rn) * (rd * rd + rn * rn) - rn * (rd * rd) * (Rn * Rn + Rd * Rd) ∧
    0 < rn * rn * (Rn * Rn + Rd * Rd) - Rd * Rd * (rd * rd + rn * rn) := by
  have h1 : rn * (Rn * Rn) * (rd * rd + rn * rn) - rn * (rd * rd) * (Rn * Rn + Rd * Rd) =
      rn * ((rn * Rn) * (rn * Rn) - (rd * Rd) * (rd * Rd)) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_sub]
    have e1 : rn * (Rn * Rn) * (rd * rd) = rn * (rd * rd) * (Rn * Rn) := by ac_rfl
    have e2 : rn * (Rn * Rn) * (rn * rn) = rn * ((rn * Rn) * (rn * Rn)) := by ac_rfl
    have e3 : rn * (rd * rd) * (Rd * Rd) = rn * ((rd * Rd) * (rd * Rd)) := by ac_rfl
    rw [e1, e2, e3]
    omega
  have h2 : rn * rn * (Rn * Rn + Rd * Rd) - Rd * Rd * (rd * rd + rn * rn) =
      (rn * Rn) * (rn * Rn) - (rd * Rd) * (rd * Rd) := by
    rw [Int.mul_add, Int.mul_add]
    have e1 : rn * rn * (Rd * Rd) = Rd * Rd * (rn * rn) := by ac_rfl
    have e2 : rn * rn * (Rn * Rn) = (rn * Rn) * (rn * Rn) := by ac_rfl
    have e3 : Rd * Rd * (rd * rd) = (rd * Rd) * (rd * Rd) := by ac_rfl
    rw [e1, e2, e3]
    omega
  have hprod_pos : 0 < rd * Rd := int_mul_pos hrd hRd
  have hdiff_pos : 0 < (rn * Rn) * (rn * Rn) - (rd * Rd) * (rd * Rd) := by
    have hfac : (rn * Rn) * (rn * Rn) - (rd * Rd) * (rd * Rd) =
        (rn * Rn - rd * Rd) * (rn * Rn + rd * Rd) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have ec : rd * Rd * (rn * Rn) = rn * Rn * (rd * Rd) := Int.mul_comm _ _
      omega
    rw [hfac]
    exact int_mul_pos (by omega) (by omega)
  rw [h1, h2]
  exact ⟨int_mul_pos hrn hdiff_pos, hdiff_pos⟩
