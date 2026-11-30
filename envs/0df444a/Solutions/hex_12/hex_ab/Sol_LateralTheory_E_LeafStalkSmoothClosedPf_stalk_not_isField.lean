-- Prove2me | solution 1 for LateralTheory.E.LeafStalkSmoothClosedPf.stalk_not_isField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:27.437071+00:00
-- url     : https://prove2.me/submissions/2839fd87-870d-4586-828d-608b435f4656

import Definitions.hex_5e.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_LeafSmoothOfNormalPf
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_83.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkSmoothClosedPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 Order
open LateralTheory LateralTheory.E LateralTheory.E.LeafStalkSmoothClosedPf
namespace LateralTheory.E.LeafStalkSmoothClosedPf
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] (y : X) (hy : y ≠ genericPoint X) :
    ¬ IsField (X.presheaf.stalk y) := by
  intro hF
  let := hF.toField
  have h0 : ringKrullDim (X.presheaf.stalk y) = 0 := ringKrullDim_eq_zero_of_field _
  rw [ringKrullDim_stalk_eq_coheight] at h0
  have hc : coheight y = 0 := by exact_mod_cast h0
  rw [coheight_eq_zero] at hc
  have h1 : y ≤ genericPoint X := genericPoint_specializes y
  have h2 : genericPoint X ≤ y := hc h1
  exact hy (Specializes.antisymm (h2 : y ⤳ genericPoint X) (h1 : genericPoint X ⤳ y)).eq
end LateralTheory.E.LeafStalkSmoothClosedPf
