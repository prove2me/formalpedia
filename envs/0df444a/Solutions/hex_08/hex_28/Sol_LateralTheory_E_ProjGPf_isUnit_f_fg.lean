-- Prove2me | solution 1 for LateralTheory.E.ProjGPf.isUnit_f_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:15.198408+00:00
-- url     : https://prove2.me/submissions/5a083461-5a03-45da-aa32-55ebb4d28d4e

import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Definitions.hex_d2.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_ProjGPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf LateralTheory.E.TorEtPf
open LateralTheory LateralTheory.E LateralTheory.E.ProjGPf
variable {S : Type} [CommRing S]
namespace LateralTheory.E.ProjGPf
theorem _root_.solution (f g : S) : IsUnit (algebraMap S (Localization.Away (f * g)) f) :=
  isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right f g)) (IsLocalization.Away.algebraMap_isUnit (f * g))
end LateralTheory.E.ProjGPf
