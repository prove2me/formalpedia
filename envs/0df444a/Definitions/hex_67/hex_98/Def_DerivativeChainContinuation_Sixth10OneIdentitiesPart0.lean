-- Prove2me | Definitions.hex_67.hex_98.Def_DerivativeChainContinuation_Sixth10OneIdentitiesPart0
-- name    : DerivativeChainContinuation_Sixth10OneIdentitiesPart0
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:07:38.06533+00:00
-- url     : https://prove2.me/theorems/6798b2bd-e885-4918-8868-7eff5ec0d2cb
-- title:
--   Sixth-power tenth-row one branch coefficient identity 0
-- statement:
--   For every complex parameter t, the exact one-branch coefficient polynomials satisfy $Q(t)G(t,P(t))=-C_0(t)$. Here P=sixth10OneP, Q=sixth10OneQ, C_j=sixth10OneCj, G=sixth10G, and G_j=sixth10Gj; all are the exact imported polynomial definitions. No disk restriction or numerical tolerance is assumed.

import Mathlib
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_c9.hex_ad.Def_DerivativeChainContinuation_Sixth10OneData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth10One_identity_0 (t : ℂ) : sixth10OneQ t*sixth10G t (sixth10OneP t)=-sixth10OneC0 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth10OneP,sixth10OnePCoeffs,sixth10OneQ,sixth10OneQCoeffs,sixth10OneC0,sixth10OneC0Coeffs,sixth10G,sixth10G0,sixth10G1,sixth10G2,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


