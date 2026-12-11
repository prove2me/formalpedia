-- Prove2me | solution 2 for CommutatorMagic.d6_unitary_orthogonal_kernels_three_real_roots
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:41:49.14274+00:00
-- url     : https://prove2.me/submissions/d898d1b9-fdbf-4aa7-a7c2-3e39a2e11021

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    let qU : Int → Int := fun u => 7 * u * u * u - 540 * u * u + 750 * u - 32
    let qO : Int → Int := fun u => 28 * u * u * u - 1890 * u * u + 2250 * u - 80
    (qU 0 < 0 ∧ qU 1 > 0 ∧ qU 2 < 0 ∧ qU 100 > 0) ∧
    (qO 0 < 0 ∧ qO 1 > 0 ∧ qO 2 < 0 ∧ qO 100 > 0) := by
  decide
