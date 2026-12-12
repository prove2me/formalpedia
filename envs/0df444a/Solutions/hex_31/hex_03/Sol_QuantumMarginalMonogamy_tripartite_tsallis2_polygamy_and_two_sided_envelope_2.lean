-- Prove2me | solution 2 for QuantumMarginalMonogamy.tripartite_tsallis2_polygamy_and_two_sided_envelope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:09:45.496602+00:00
-- url     : https://prove2.me/submissions/1be76b62-3856-4022-ad90-f606fe94263e

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (s pA pB pC pAB pAC pBC pABC : Int)
    (hS_ABC : 0 ≤ s - pA - pB - pC + pAB + pAC + pBC - pABC)
    (hS_BC_symA : 0 ≤ s + pA - pB - pC - pAB - pAC + pBC + pABC)
    (hS_AC_symB : 0 ≤ s - pA + pB - pC - pAB + pAC - pBC + pABC)
    (hS_AB_symC : 0 ≤ s - pA - pB + pC + pAB - pAC - pBC + pABC) :
    let I_AB := s - pA - pB + pAB
    let I_AC := s - pA - pC + pAC
    let I_BC := s - pB - pC + pBC
    let I_A_BC := s - pA - pBC + pABC
    let I3 := I_AB + I_AC - I_A_BC
    0 ≤ I3 ∧ I_A_BC ≤ I_AB + I_AC ∧
    I3 ≤ 2 * I_BC ∧ I3 ≤ 2 * I_AC ∧ I3 ≤ 2 * I_AB := by
  omega
