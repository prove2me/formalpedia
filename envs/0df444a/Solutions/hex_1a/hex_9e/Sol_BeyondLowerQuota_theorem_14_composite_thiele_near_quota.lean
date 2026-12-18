-- Prove2me | solution 1 for BeyondLowerQuota.theorem_14_composite_thiele_near_quota
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:40:23.396725+00:00
-- url     : https://prove2.me/submissions/0bdc0381-3d64-427e-9a42-de58ef601f8c

import Theorems.hex_52.hex_1f.Thm_BeyondLowerQuota_slav_refinement_app_near_quota
import Theorems.hex_d5.hex_c8.Thm_BeyondLowerQuota_theorem_14_refines_of_app_near_quota

open BeyondLowerQuota

theorem solution (len : ℕ∞) (w : ℕ → ℕ → ℝ)
    (hw : IsCompositeThieleSeq len w) :
    SatisfiesAppNearQuota (compositeThieleRule len w) ↔
      Refines (compositeThieleRule len w) slavRule :=
  ⟨theorem_14_refines_of_app_near_quota len w hw,
    slav_refinement_app_near_quota (compositeThieleRule len w)⟩
