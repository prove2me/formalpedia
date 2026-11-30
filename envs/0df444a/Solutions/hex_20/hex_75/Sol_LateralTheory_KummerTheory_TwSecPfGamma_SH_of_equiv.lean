-- Prove2me | solution 1 for LateralTheory.KummerTheory.TwSecPfGamma.SH_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:36:48.548148+00:00
-- url     : https://prove2.me/submissions/7fa79166-73ad-4a43-9642-d9c9ca679028

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_48.hex_de.Def_Development_EtaleCohomology_KummerTheory_TwSecPfGamma
import Theorems.hex_2a.hex_11.Thm_LateralTheory_KummerTheory_TwSecPfGamma_henselian_of_equiv
import Theorems.hex_6c.hex_a9.Thm_LateralTheory_KummerTheory_TwSecPfGamma_sepClosed_of_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwSecPfGamma
namespace LateralTheory.KummerTheory.TwSecPfGamma
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) (h : SH A) : SH B := by
  obtain ⟨hA, hs⟩ := h
  haveI := hA
  haveI := henselian_of_equiv e
  refine ⟨inferInstance, ?_⟩
  haveI := hs
  exact sepClosed_of_equiv (IsLocalRing.ResidueField.mapEquiv e)
end LateralTheory.KummerTheory.TwSecPfGamma
