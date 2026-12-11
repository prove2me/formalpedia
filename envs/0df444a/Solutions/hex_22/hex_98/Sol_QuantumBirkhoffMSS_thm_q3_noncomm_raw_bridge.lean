-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_q3_noncomm_raw_bridge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:38:30.408431+00:00
-- url     : https://prove2.me/submissions/ad60410e-1709-444a-a4ec-035f361a6522

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution :
    mat3Tr (q3A q3H1) = 75 ∧ mat3Tr (q3A q3H2) = 75 ∧ mat3Tr (q3A q3H3) = 75 ∧
    0 < mat3FrobSq (mat3Comm (q3A q3H1) (q3A q3H2)) ∧
    18 * mat3D3 (q3A q3H1) (q3A q3H2) (q3A q3H3) =
      4 * (75 * 75 * 75) +
      3 * 75 * (mat3FrobSq (q3Hs q3H1) + mat3FrobSq (q3Hs q3H2) + mat3FrobSq (q3Hs q3H3)) +
      12 * (mat3Tr (mat3Mul (mat3Mul (q3Hs q3H1) (q3Hs q3H1)) (q3Hs q3H1)) +
            mat3Tr (mat3Mul (mat3Mul (q3Hs q3H2) (q3Hs q3H2)) (q3Hs q3H2)) +
            mat3Tr (mat3Mul (mat3Mul (q3Hs q3H3) (q3Hs q3H3)) (q3Hs q3H3))) := by
  decide
