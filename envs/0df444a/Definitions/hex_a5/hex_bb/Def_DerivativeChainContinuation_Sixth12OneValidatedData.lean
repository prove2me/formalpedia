-- Prove2me | Definitions.hex_a5.hex_bb.Def_DerivativeChainContinuation_Sixth12OneValidatedData
-- name    : DerivativeChainContinuation_Sixth12OneValidatedData
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:36:38.198823+00:00
-- url     : https://prove2.me/theorems/a5bb3678-fb56-4ef8-b399-cc30be3bb0e6
-- title:
--   Sixth-power twelfth-row one branch Newton data
-- statement:
--   The Newton coefficient vector consists of the five exact imported error polynomials; the Newton bound vector retains the original five rational bounds. This is the original coefficient data without additional hypotheses.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 10-10, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 12-21, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 23-30, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 32-72, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 8-9, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Definitions.hex_60.hex_fe.Def_DerivativeChainContinuation_Sixth12OneData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators
noncomputable def sixth12OneNewtonCoefficients (j : Fin 5) : ℂ → ℂ :=
  ![sixth12OneC0,sixth12OneC1,sixth12OneC2,sixth12OneC3,sixth12OneC4] j

noncomputable def sixth12OneNewtonBounds : Fin 5 → ℝ := ![3/500000000,1/20,13,15,1]
end DerivativeChainContinuation


