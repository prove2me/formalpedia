-- Prove2me | solution 1 for Formalism.Per6.Loc2.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:10:55.188693+00:00
-- url     : https://prove2.me/submissions/0dbfb84c-296b-431b-bcdb-7156522a99b4

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.Per6
open GroundTheory.PAdicHodge
variable {A : Type} [CommRing A] (a t : A)
variable {a t}
namespace Formalism.Per6
namespace Loc2
theorem _root_.solution {E : Type} [CommRing E] {f g : Loc2 a t →+* E}
    (h : ∀ x, f (Loc2.mk₀ a t x) = g (Loc2.mk₀ a t x)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A (Localization.Away a) t))
    (S := Localization.Away (algebraMap A (Localization.Away a) t))
    (IsLocalization.ringHom_ext (Submonoid.powers a) (S := Localization.Away a) (RingHom.ext h))
end Loc2
end Formalism.Per6
