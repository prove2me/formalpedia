-- Prove2me | solution 1 for LateralTheory.E.IdemCoverPf.IdemCover_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:49.45606+00:00
-- url     : https://prove2.me/submissions/803bfeea-b53e-48d8-8598-769f75db5801

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
import Theorems.hex_a0.hex_69.Thm_LateralTheory_E_IdemCoverPf_integral
import Theorems.hex_0a.hex_c8.Thm_LateralTheory_E_IdemCoverPf_frac
import Theorems.hex_02.hex_d9.Thm_LateralTheory_E_IdemCoverPf_domain
import Theorems.hex_8d.hex_0a.Thm_LateralTheory_E_IdemCoverPf_spS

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
namespace LateralTheory.E.IdemCoverPf
theorem _root_.solution : LateralTheory.E.DomCoverPf.IdemCover := by
  intro C0
  haveI : Algebra.IsIntegral C0 (D C0) := integral
  refine ⟨CommRingCat.of (D C0), CommRingCat.ofHom (algebraMap C0 (D C0)), ?_, ?_, ?_⟩
  · intro x; exact Algebra.IsIntegral.isIntegral (R := C0) (x : D C0)
  · intro q hq; exact spS q hq
  · intro r _
    exact ⟨domain r, frac r⟩
end LateralTheory.E.IdemCoverPf
