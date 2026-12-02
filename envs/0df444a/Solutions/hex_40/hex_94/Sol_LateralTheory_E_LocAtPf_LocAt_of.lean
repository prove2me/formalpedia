-- Prove2me | solution 1 for LateralTheory.E.LocAtPf.LocAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:41:36.57629+00:00
-- url     : https://prove2.me/submissions/f5554b3a-a484-47fc-a3d1-d14e6363a646

import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
import Definitions.hex_1f.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LocAtPf
import Theorems.hex_c3.hex_ce.Thm_LateralTheory_E_LocAtPf_locIE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.LocAtPf
variable {A : Type} [CommRing A] (S : Submonoid A)
variable (B : Type) [CommRing B] [Algebra A B] [IsLocalization S B]
namespace LateralTheory.E.LocAtPf
theorem _root_.solution : LateralTheory.E.SHExistsPf.LocAt := by
  intro A r _
  exact locIE r.primeCompl (Localization.AtPrime r)
end LateralTheory.E.LocAtPf
