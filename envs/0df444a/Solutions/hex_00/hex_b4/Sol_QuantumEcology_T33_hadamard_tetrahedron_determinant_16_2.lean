-- Prove2me | solution 2 for QuantumEcology.T33_hadamard_tetrahedron_determinant_16
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:21:03.727496+00:00
-- url     : https://prove2.me/submissions/bed51dfa-83d8-457d-8a81-a4e9e6faa19e

theorem solution :
    -- Compute det(W_tet) by cofactor expansion along row 1:
    let c0 := (1 : Int) * (1 * 1 - (-1) * (-1)) - (-1) * ((-1) * 1 - (-1) * (-1)) + (-1) * ((-1) * (-1) - 1 * (-1))
    let c1 := (1 : Int) * (1 * 1 - (-1) * (-1)) - (-1) * (1 * 1 - (-1) * 1) + (-1) * (1 * (-1) - 1 * 1)
    let c2 := (1 : Int) * ((-1) * 1 - (-1) * (-1)) - 1 * (1 * 1 - (-1) * 1) + (-1) * (1 * (-1) - (-1) * 1)
    let c3 := (1 : Int) * ((-1) * (-1) - 1 * (-1)) - 1 * (1 * (-1) - 1 * 1) + (-1) * (1 * (-1) - (-1) * 1)
    let detW := 1 * c0 - 1 * c1 + 1 * c2 - 1 * c3
    detW = -16 ∧ detW * detW = 256 := by
  refine ⟨by decide, by decide⟩
