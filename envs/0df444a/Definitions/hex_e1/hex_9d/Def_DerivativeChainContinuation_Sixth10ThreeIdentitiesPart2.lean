-- Prove2me | Definitions.hex_e1.hex_9d.Def_DerivativeChainContinuation_Sixth10ThreeIdentitiesPart2
-- name    : DerivativeChainContinuation_Sixth10ThreeIdentitiesPart2
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:07:58.883584+00:00
-- url     : https://prove2.me/theorems/e19df879-f827-4384-8c65-2d29d584ca6f
-- title:
--   Sixth-power tenth-row three branch coefficient identity 2
-- statement:
--   For every complex parameter t, the exact three-branch coefficient polynomials satisfy $Q(t)(G_2(t)-180P(t))=-C_2(t)$. Here P=sixth10ThreeP, Q=sixth10ThreeQ, C_j=sixth10ThreeCj, G=sixth10G, and G_j=sixth10Gj; all are the exact imported polynomial definitions. No disk restriction or numerical tolerance is assumed.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeIdentities.lean, lines 13-16, SHA-256 f1d870abf2172212174f7c83275810f13cd5bff67fec8e530a607e20d9a752d8. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeIdentities.lean, lines 18-21, SHA-256 f1d870abf2172212174f7c83275810f13cd5bff67fec8e530a607e20d9a752d8. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeIdentities.lean, lines 23-26, SHA-256 f1d870abf2172212174f7c83275810f13cd5bff67fec8e530a607e20d9a752d8. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10ThreeIdentities.lean, lines 8-11, SHA-256 f1d870abf2172212174f7c83275810f13cd5bff67fec8e530a607e20d9a752d8. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_56.hex_8a.Def_DerivativeChainContinuation_Sixth10ThreeData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth10Three_identity_2 (t : ℂ) : sixth10ThreeQ t*(sixth10G2 t-180*sixth10ThreeP t)=-sixth10ThreeC2 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth10ThreeP,sixth10ThreePCoeffs,sixth10ThreeQ,sixth10ThreeQCoeffs,sixth10ThreeC2,sixth10ThreeC2Coeffs,sixth10G,sixth10G0,sixth10G1,sixth10G2,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


