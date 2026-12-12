-- Prove2me | solution 1 for QuantumMarginalMonogamy.three_qubit_midpoint_and_tangle_duality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:04:41.063714+00:00
-- url     : https://prove2.me/submissions/a3bdf916-1449-4662-9fb1-64a797e2ce7e

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (qA qB qC cAB2 cAC2 cBC2 caAB2 caAC2 caBC2 tau3 : Int)
    (hCKW_A : qA = cAB2 + cAC2 + tau3)
    (hCKW_B : qB = cAB2 + cBC2 + tau3)
    (hCKW_C : qC = cAC2 + cBC2 + tau3)
    (hGMS_AB : caAB2 = cAB2 + tau3)
    (hGMS_AC : caAC2 = cAC2 + tau3)
    (hGMS_BC : caBC2 = cBC2 + tau3) :
    2 * qA = (cAB2 + cAC2) + (caAB2 + caAC2) ∧
    qA + qB - qC = 2 * cAB2 + tau3 ∧
    qA + qB - qC = cAB2 + caAB2 ∧
    (cAB2 + cAC2 + cBC2) + (caAB2 + caAC2 + caBC2) = qA + qB + qC ∧
    (caAB2 + caAC2 + caBC2) - (cAB2 + cAC2 + cBC2) = 3 * tau3 := by
  omega
