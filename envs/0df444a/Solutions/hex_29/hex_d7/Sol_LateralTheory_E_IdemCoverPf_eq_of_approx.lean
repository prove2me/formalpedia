-- Prove2me | solution 1 for LateralTheory.E.IdemCoverPf.eq_of_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:42:29.190141+00:00
-- url     : https://prove2.me/submissions/aa095b6a-5cd0-4f64-99cc-67a1ecdb320c

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
import Theorems.hex_d4.hex_bd.Thm_LateralTheory_E_IdemCoverPf_approx
import Theorems.hex_9e.hex_71.Thm_LateralTheory_E_IdemCoverPf_unit_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open LateralTheory LateralTheory.E LateralTheory.E.IdemCoverPf
variable (C : Type) [CommRing C]
variable {C}
variable (r : Ideal (D C)) [r.IsPrime]
local notation "L" => Localization.AtPrime r
namespace LateralTheory.E.IdemCoverPf
theorem _root_.solution (s : D C) : ∃ c : C, algebraMap (D C) L s = algebraMap (D C) L (algebraMap C (D C) c) := by
  obtain ⟨ε, hε, c, h⟩ := approx r s
  refine ⟨c, ?_⟩
  have h' := congrArg (algebraMap (D C) L) h
  rw [map_mul, map_mul] at h'
  exact (unit_of r ε hε).mul_left_cancel h'
end LateralTheory.E.IdemCoverPf
