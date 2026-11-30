-- Prove2me | solution 1 for LateralTheory.E.TorEtPf.away_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:41.635069+00:00
-- url     : https://prove2.me/submissions/59865b9e-7a01-4150-9271-935ab14a6692

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Theorems.hex_9e.hex_7a.Thm_LateralTheory_E_TorEtPf_awayMap_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorEtPf
namespace LateralTheory.E.TorEtPf
theorem _root_.solution (P : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop) (hP : RingHom.RespectsIso @P)
    (S C ι : Type) [CommRing S] [CommRing C] [Algebra S C] (f : S)
    (e : Localization.Away (algebraMap S C f) ≃ₐ[S] (ι → Localization.Away f))
    (hb : P (algebraMap (Localization.Away f) (ι → Localization.Away f))) :
    P (Localization.awayMap (algebraMap S C) f) := by
  rw [awayMap_eq S C ι f e]
  exact hP.1 _ e.symm.toRingEquiv hb
end LateralTheory.E.TorEtPf
