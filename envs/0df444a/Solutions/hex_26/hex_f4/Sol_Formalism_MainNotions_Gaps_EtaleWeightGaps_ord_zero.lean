-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.ord_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T11:37:28.431525+00:00
-- url     : https://prove2.me/submissions/71519839-146c-4a40-86a7-92d2c19996cf

import Mathlib
import Definitions.hex_43.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsPowSmulMemBall
import Theorems.hex_9b.hex_f3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_vL_zero
import Theorems.hex_1e.hex_13.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (A : Type*) [CommRing A] [Algebra O A]
variable {O A}
attribute [instance] IsDVRAt.isDomain IsDVRAt.isDVR
variable {ϖ : O}
variable (ζ : Pts O A) [IsDVRAt ζ]
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (h : IsUnif A ϖ) : ord ϖ ζ 0 = ⊤ := by
  rw [ord_of_mem ζ h (As O A).zero_mem]
  have : (⟨0, (As O A).zero_mem⟩ : ↥(As O A)) = 0 := rfl
  rw [this, vL_zero, ENat.map_top]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
