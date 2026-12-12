-- Prove2me | solution 1 for QuantumMarginalMonogamy.tsallis2_ssa_swap_factorization_and_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:10:13.63726+00:00
-- url     : https://prove2.me/submissions/ab08a833-3d93-432c-8c63-940c2f25a66f

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (s pA pB pC pAB pAC pBC pABC : Int)
    (hS_AC_symB : 0 ≤ s - pA + pB - pC - pAB + pAC - pBC + pABC) :
    let I_AC := s - pA - pC + pAC
    let I3 := s - pA - pB - pC + pAB + pAC + pBC - pABC
    let Delta_SSA := pB + pABC - pAB - pBC
    Delta_SSA = I_AC - I3 ∧
    2 * Delta_SSA = (s - pA + pB - pC - pAB + pAC - pBC + pABC) - I3 ∧
    -I3 ≤ 2 * Delta_SSA ∧
    -I_AC ≤ Delta_SSA := by
  omega
