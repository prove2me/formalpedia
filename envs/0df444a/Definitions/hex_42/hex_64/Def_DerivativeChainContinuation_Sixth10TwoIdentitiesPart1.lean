-- Prove2me | Definitions.hex_42.hex_64.Def_DerivativeChainContinuation_Sixth10TwoIdentitiesPart1
-- name    : DerivativeChainContinuation_Sixth10TwoIdentitiesPart1
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:06:41.41706+00:00
-- url     : https://prove2.me/theorems/42643e5e-fd52-4637-ac17-3b86e35312cd
-- title:
--   Sixth-power tenth-row two branch coefficient identity 1
-- statement:
--   For every complex parameter t, the exact two-branch coefficient polynomials satisfy $Q(t)(G_1(t)+2G_2(t)P(t)-180P(t)^2)=1-C_1(t)$. Here P=sixth10TwoP, Q=sixth10TwoQ, C_j=sixth10TwoCj, G=sixth10G, and G_j=sixth10Gj; all are the exact imported polynomial definitions. No disk restriction or numerical tolerance is assumed.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoIdentities.lean, lines 13-16, SHA-256 2f7465434e88eff3ff6fdd35c44d56f963ce9cb455db4939f30a6d07e4c221f4. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoIdentities.lean, lines 18-21, SHA-256 2f7465434e88eff3ff6fdd35c44d56f963ce9cb455db4939f30a6d07e4c221f4. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoIdentities.lean, lines 23-26, SHA-256 2f7465434e88eff3ff6fdd35c44d56f963ce9cb455db4939f30a6d07e4c221f4. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10TwoIdentities.lean, lines 8-11, SHA-256 2f7465434e88eff3ff6fdd35c44d56f963ce9cb455db4939f30a6d07e4c221f4. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_31.hex_c6.Def_DerivativeChainContinuation_Sixth10TwoData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth10Two_identity_1 (t : ℂ) : sixth10TwoQ t*(sixth10G1 t+2*sixth10G2 t*sixth10TwoP t-180*(sixth10TwoP t)^2)=1-sixth10TwoC1 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth10TwoP,sixth10TwoPCoeffs,sixth10TwoQ,sixth10TwoQCoeffs,sixth10TwoC1,sixth10TwoC1Coeffs,sixth10G,sixth10G0,sixth10G1,sixth10G2,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


