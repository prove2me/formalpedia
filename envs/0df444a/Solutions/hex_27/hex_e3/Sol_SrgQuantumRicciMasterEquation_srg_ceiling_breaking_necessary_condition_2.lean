-- Prove2me | solution 2 for SrgQuantumRicciMasterEquation.srg_ceiling_breaking_necessary_condition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:59:05.344927+00:00
-- url     : https://prove2.me/submissions/3486ce3c-dc55-4988-b2c3-c18d16c123df

import Theorems.hex_68.hex_9f.Thm_SrgQuantumRicciMasterEquation_mul_ge_mul_of_ge

open SrgQuantumRicciMasterEquation

theorem solution (v k lam mu : Int)
    (hv : v ≥ 5) (hmu : mu ≥ 2)
    (hbreak : (2 * k * mu - 4 * k + 4 * mu - lam * lam) * v < 4 * mu) :
    lam * lam > 2 * k * (mu - 2) := by
  rcases Int.le_total (lam * lam) (2 * k * (mu - 2)) with hge | hlt
  · exfalso
    have h1 : 2 * k * mu - 4 * k - lam * lam ≥ 0 := by
      have heq : 2 * k * mu - 4 * k = 2 * k * (mu - 2) := by grind
      omega
    have h2 : (2 * k * mu - 4 * k + 4 * mu - lam * lam) ≥ 4 * mu := by omega
    have h3 : (2 * k * mu - 4 * k + 4 * mu - lam * lam) * v ≥ (4 * mu) * 5 :=
      mul_ge_mul_of_ge h2 hv (by omega) (by omega)
    omega
  · rcases Int.le_iff_lt_or_eq.mp hlt with hstrict | heq_eq
    · exact hstrict
    · exfalso
      have h1 : 2 * k * mu - 4 * k - lam * lam = 0 := by
        have heq : 2 * k * mu - 4 * k = 2 * k * (mu - 2) := by grind
        omega
      have h2 : (2 * k * mu - 4 * k + 4 * mu - lam * lam) = 4 * mu := by omega
      have h3 : (4 * mu) * v ≥ (4 * mu) * 5 :=
        mul_ge_mul_of_ge (by omega : 4 * mu ≥ 4 * mu) hv (by omega) (by omega)
      rw [h2] at hbreak
      omega
