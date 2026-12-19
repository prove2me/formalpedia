-- Prove2me | Definitions.hex_0d.hex_70.Def_DerivativeChainContinuation_Sixth12OneValidatedNonzero
-- name    : DerivativeChainContinuation_Sixth12OneValidatedNonzero
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:39:17.08749+00:00
-- url     : https://prove2.me/theorems/0d70d7df-aed1-464f-896a-f741c4a3f1cc
-- title:
--   Sixth-power twelfth-row one branch inverse multiplier is nonzero
-- statement:
--   For every complex t with norm at most2, sixth12OneQ(t) is nonzero.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 10-10, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 12-21, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 23-30, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 32-72, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneValidated.lean, lines 8-9, SHA-256 20dad4f321a9836226f5885eac117a59b01f38f2459d377d601d10731db28946. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Definitions.hex_62.hex_5e.Def_DerivativeChainContinuation_Sixth12OneIdentitiesPart1
import Definitions.hex_b4.hex_10.Def_DerivativeChainContinuation_Sixth12OneBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators
theorem sixth12One_Q_nonzero (t : ℂ) (ht : ‖t‖≤2) : sixth12OneQ t≠0 := by
  intro h
  have hh:=sixth12One_identity_1 t
  rw [h,zero_mul] at hh
  have hc : sixth12OneC1 t=1 := by linear_combination hh
  have hb:=sixth12One_bound_1 t ht
  rw [hc,norm_one] at hb
  norm_num at hb
end DerivativeChainContinuation


