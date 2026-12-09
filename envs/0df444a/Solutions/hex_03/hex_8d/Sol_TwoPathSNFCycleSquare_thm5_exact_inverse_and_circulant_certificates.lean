-- Prove2me | solution 1 for TwoPathSNFCycleSquare.thm5_exact_inverse_and_circulant_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:30:43.393636+00:00
-- url     : https://prove2.me/submissions/fcb830f9-fc2b-4841-8de2-4849922dba86

import Definitions.hex_99.hex_b3.Def_TwoPathSNFCycleSquareCore_8CY991

open TwoPathSNFCycleSquare

theorem solution :
    checkInv 4 = true ∧ checkInv 5 = true ∧ checkInv 6 = true ∧
    checkInv 7 = true ∧ checkInv 8 = true ∧
    eqInt (delta2C 8 4) (-2) = true ∧ eqInt (delta2C 9 4) (-1) = true ∧
    eqInt (delta2C 10 5) (-2) = true ∧ eqInt (delta2C 11 5) (-2) = true := by
  decide
