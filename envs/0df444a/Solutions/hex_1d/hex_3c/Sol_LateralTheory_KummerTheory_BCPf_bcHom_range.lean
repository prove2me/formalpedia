-- Prove2me | solution 1 for LateralTheory.KummerTheory.BCPf.bcHom_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:40:00.382422+00:00
-- url     : https://prove2.me/submissions/bc12c308-a14d-4478-8f13-6fd175365102

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_8c.hex_cf.Def_Development_EtaleCohomology_KummerTheory_BcHomIsPullback
import Theorems.hex_40.hex_aa.Thm_LateralTheory_KummerTheory_BCPf_bcHom_isPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.BCPf
open LateralTheory.KummerTheory.ContCut
namespace LateralTheory.KummerTheory.BCPf
theorem _root_.solution {U X : Scheme.{0}} {R A : CommRingCat.{0}} (f : U ⟶ X) (p : X ⟶ Spec R) (r : U ⟶ Spec R)
    (e : f ≫ p = r) (s : R ⟶ A) (x : ↥(pullback p (Spec.map s))) (hx : pullback.fst p (Spec.map s) x ∈ Set.range f) :
    x ∈ Set.range (bcHom f p r e s) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback (bcHom_isPullback f p r e s) x u hu.symm
  exact ⟨q, hq⟩
end LateralTheory.KummerTheory.BCPf
