-- Prove2me | Definitions.hex_44.hex_6b.Def_DerivativeChainContinuation_Sixth10OneIdentities
-- name    : DerivativeChainContinuation_Sixth10OneIdentities
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:13:01.985245+00:00
-- url     : https://prove2.me/theorems/446bc273-b62e-447a-ac40-a4a100dc691f
-- title:
--   Sixth-power tenth-row one branch coefficient identity 3
-- statement:
--   For every complex parameter t, the exact one-branch coefficient polynomials satisfy $-60Q(t)=-C_3(t)$. Here P=sixth10OneP, Q=sixth10OneQ, C_j=sixth10OneCj, G=sixth10G, and G_j=sixth10Gj; all are the exact imported polynomial definitions. No disk restriction or numerical tolerance is assumed.

import Definitions.hex_67.hex_98.Def_DerivativeChainContinuation_Sixth10OneIdentitiesPart0
import Definitions.hex_43.hex_54.Def_DerivativeChainContinuation_Sixth10OneIdentitiesPart1
import Definitions.hex_6f.hex_ca.Def_DerivativeChainContinuation_Sixth10OneIdentitiesPart2
import Mathlib
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_c9.hex_ad.Def_DerivativeChainContinuation_Sixth10OneData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth10One_identity_3 (t : ℂ) : -60*sixth10OneQ t=-sixth10OneC3 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth10OneP,sixth10OnePCoeffs,sixth10OneQ,sixth10OneQCoeffs,sixth10OneC3,sixth10OneC3Coeffs,sixth10G,sixth10G0,sixth10G1,sixth10G2,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


