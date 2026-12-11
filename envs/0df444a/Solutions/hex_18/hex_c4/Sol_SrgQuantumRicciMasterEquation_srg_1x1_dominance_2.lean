-- Prove2me | solution 2 for SrgQuantumRicciMasterEquation.srg_1x1_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:55:35.836074+00:00
-- url     : https://prove2.me/submissions/a992d29a-d10c-4324-ac38-ac5f1b6a4be2

import Theorems.hex_68.hex_9f.Thm_SrgQuantumRicciMasterEquation_mul_ge_mul_of_ge

open SrgQuantumRicciMasterEquation

theorem solution (v k lam : Int) (hv : v ≥ 5) (hk : k ≥ 2) :
    (lam * v + 4) < (2 * k + lam) * v := by
  have h1 : 2 * k * v ≥ 4 * 5 := mul_ge_mul_of_ge (by omega : 2 * k ≥ 4) hv (by omega) (by omega)
  have heq : (2 * k + lam) * v - (lam * v + 4) = 2 * k * v - 4 := by grind
  omega
