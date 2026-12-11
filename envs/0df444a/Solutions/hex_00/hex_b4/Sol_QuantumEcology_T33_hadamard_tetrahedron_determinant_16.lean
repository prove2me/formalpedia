-- Prove2me | solution 1 for QuantumEcology.T33_hadamard_tetrahedron_determinant_16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:19:58.849074+00:00
-- url     : https://prove2.me/submissions/c7efaada-ec73-4c78-8a8b-746216840f0e

import Mathlib.Tactic

theorem solution :
    let c0 := (1 : Int) * (1 * 1 - (-1) * (-1)) - (-1) * ((-1) * 1 - (-1) * (-1)) + (-1) * ((-1) * (-1) - 1 * (-1))
    let c1 := (1 : Int) * (1 * 1 - (-1) * (-1)) - (-1) * (1 * 1 - (-1) * 1) + (-1) * (1 * (-1) - 1 * 1)
    let c2 := (1 : Int) * ((-1) * 1 - (-1) * (-1)) - 1 * (1 * 1 - (-1) * 1) + (-1) * (1 * (-1) - (-1) * 1)
    let c3 := (1 : Int) * ((-1) * (-1) - 1 * (-1)) - 1 * (1 * (-1) - 1 * 1) + (-1) * (1 * (-1) - (-1) * 1)
    let detW := 1 * c0 - 1 * c1 + 1 * c2 - 1 * c3
    detW = -16 ∧ detW * detW = 256 := by intros; constructor <;> decide
