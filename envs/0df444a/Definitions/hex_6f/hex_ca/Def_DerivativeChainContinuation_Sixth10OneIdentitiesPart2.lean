-- Prove2me | Definitions.hex_6f.hex_ca.Def_DerivativeChainContinuation_Sixth10OneIdentitiesPart2
-- name    : DerivativeChainContinuation_Sixth10OneIdentitiesPart2
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:04:09.91335+00:00
-- url     : https://prove2.me/theorems/6fca7a69-e498-4f52-b428-fc2d41521cea
-- title:
--   Sixth-power tenth-row one branch coefficient identity 2
-- statement:
--   For every complex parameter t, the exact one-branch coefficient polynomials satisfy $Q(t)(G_2(t)-180P(t))=-C_2(t)$. Here P=sixth10OneP, Q=sixth10OneQ, C_j=sixth10OneCj, G=sixth10G, and G_j=sixth10Gj; all are the exact imported polynomial definitions. No disk restriction or numerical tolerance is assumed.

import Mathlib
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_c9.hex_ad.Def_DerivativeChainContinuation_Sixth10OneData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth10One_identity_2 (t : ℂ) : sixth10OneQ t*(sixth10G2 t-180*sixth10OneP t)=-sixth10OneC2 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth10OneP,sixth10OnePCoeffs,sixth10OneQ,sixth10OneQCoeffs,sixth10OneC2,sixth10OneC2Coeffs,sixth10G,sixth10G0,sixth10G1,sixth10G2,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


