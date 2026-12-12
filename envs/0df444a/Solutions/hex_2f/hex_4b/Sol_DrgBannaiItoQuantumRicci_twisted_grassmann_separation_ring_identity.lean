-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.twisted_grassmann_separation_ring_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:57:24.168488+00:00
-- url     : https://prove2.me/submissions/26bf4cee-624c-4e3f-a109-4478b75b4dae

import Mathlib

theorem solution (x : Int) :
    (4 * (x * x - 17 * x) + 777 = 4 * (x * x - 8 * x - 21) + (861 - 36 * x)) ∧
    (4 * ((11 : Int) * 11 - 17 * 11) + 777 = 513) ∧
    (4 * ((5 : Int)  * 5  - 17 * 5)  + 777 = 537) ∧
    (4 * ((3 : Int)  * 3  - 17 * 3)  + 777 = 609) ∧
    (4 * ((-1 : Int) * (-1) - 17 * (-1)) + 777 = 849) ∧
    (4 * ((-3 : Int) * (-3) - 17 * (-3)) + 777 = 1017) ∧
    ((17 : Int) * 17 < 37 * 9) ∧
    ((37 : Int) * (465 * 465) < 7282 * 7282) ∧
    ((18248 : Int) * 18248 < 37 * (3000 * 3000) ∧ (37 : Int) * (3000 * 3000) < 18251 * 18251) ∧
    ((513 : Int) < 537) := by
  refine ⟨by ring, ?_⟩
  norm_num
