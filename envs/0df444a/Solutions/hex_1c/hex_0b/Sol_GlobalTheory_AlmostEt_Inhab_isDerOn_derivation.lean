-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.isDerOn_derivation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:50.403989+00:00
-- url     : https://prove2.me/submissions/96656ebe-cfce-46e5-843d-d5dc73ca7c32

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
variable {A S M : Type*} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
namespace GlobalTheory.AlmostEt.Inhab
theorem _root_.solution [Module A M] (D : Derivation A S M) (B : Subalgebra A S) :
    IsDerOn B (D : S → M) :=
  ⟨fun x _ y _ => D.map_add x y, fun x _ y _ => D.leibniz x y, fun a => D.map_algebraMap a⟩
end GlobalTheory.AlmostEt.Inhab
