-- Prove2me | Definitions.hex_14.hex_4c.Def_DerivativeChainContinuation_Sixth12OneValidatedShift
-- name    : DerivativeChainContinuation_Sixth12OneValidatedShift
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:45:26.258471+00:00
-- url     : https://prove2.me/theorems/144cb767-dc80-47d2-9bf9-732eb973537d
-- title:
--   Sixth-power twelfth-row one branch shift identity
-- statement:
--   For every complex t and y, Q(t)G(t,P(t)+y)=y−polynomialContractionMap(4,c,t,y), using the exact one branch coefficient vector c.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 10-10, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 12-21, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 23-30, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 32-72, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 8-9, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Definitions.hex_a5.hex_bb.Def_DerivativeChainContinuation_Sixth12OneValidatedData
import Definitions.hex_79.hex_e1.Def_DerivativeChainContinuation_Sixth12OneIdentities
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators
theorem sixth12One_shift_identity (t y : ℂ) :
    sixth12OneQ t*sixth12G t (sixth12OneP t+y)=y-polynomialContractionMap 4 sixth12OneNewtonCoefficients t y := by
  have h0:=sixth12One_identity_0 t
  have h1:=sixth12One_identity_1 t
  have h2:=sixth12One_identity_2 t
  have h3:=sixth12One_identity_3 t
  have h4:=sixth12One_identity_4 t
  norm_num [polynomialContractionMap,sixth12OneNewtonCoefficients,Fin.sum_univ_succ]
  dsimp only [sixth12G] at h0 ⊢
  linear_combination h0+y*h1+y^2*h2+y^3*h3+y^4*h4
end DerivativeChainContinuation


