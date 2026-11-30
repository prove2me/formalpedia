-- Prove2me | solution 1 for MazurTransfer.order27_certificate_tlTTwo_s12_tlTTwo_s13
-- status  : ACCEPTED   (prove)
-- author  : @Vas
-- created : 2026-10-06T14:47:18.720403+00:00
-- url     : https://prove2.me/submissions/54c06f42-b2c3-4ed7-a4f3-7af43f2179e9

import Theorems.hex_78.hex_06.Thm_MazurTransfer_order27_leaf_tlTTwo_s12
import Theorems.hex_61.hex_2e.Thm_MazurTransfer_order27_leaf_tlTTwo_s13

open MazurTorsion.Kubert

theorem solution :
  (∀ {f ξ : ℚ} (hT : (tlT0 f ξ + tlT1 f ξ) + (tlT2 f ξ + tlT3 f ξ) = 0),
(tlNSqP3c7 f ξ + tlNSqP3c8 f ξ + tlNSqP3c9 f ξ) * (tlD0 f ξ + tlD1 f ξ) =
      (((tlTTwoP12c0 f ξ + tlTTwoP12c1 f ξ) + (tlTTwoP12c2 f ξ + tlTTwoP12c3 f ξ)) +
        ((tlTTwoP12c4 f ξ + tlTTwoP12c5 f ξ) + (tlTTwoP12c6 f ξ + tlTTwoP12c7 f ξ))) +
        (((tlTTwoP12c8 f ξ + tlTTwoP12c9 f ξ) + (tlTTwoP12c10 f ξ + tlTTwoP12c11 f ξ)) +
        (tlTTwoP12c12 f ξ + tlTTwoP12c13 f ξ)))
  ∧ (∀ {f ξ : ℚ} (hT : (tlT0 f ξ + tlT1 f ξ) + (tlT2 f ξ + tlT3 f ξ) = 0),
(tlNSqP3c10 f ξ + tlNSqP3c11 f ξ) * (tlD0 f ξ + tlD1 f ξ) =
      (((tlTTwoP13c0 f ξ + tlTTwoP13c1 f ξ) + (tlTTwoP13c2 f ξ + tlTTwoP13c3 f ξ)) +
        ((tlTTwoP13c4 f ξ + tlTTwoP13c5 f ξ) + (tlTTwoP13c6 f ξ + tlTTwoP13c7 f ξ))) +
        (((tlTTwoP13c8 f ξ + tlTTwoP13c9 f ξ) + (tlTTwoP13c10 f ξ + tlTTwoP13c11 f ξ)) +
        tlTTwoP13c12 f ξ)) := by
  exact ⟨MazurTransfer.order27_leaf_tlTTwo_s12, MazurTransfer.order27_leaf_tlTTwo_s13⟩

#print axioms solution
