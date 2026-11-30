-- Prove2me | solution 1 for LateralTheory.KummerTheory.BCPf.bcHom_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:35:52.898135+00:00
-- url     : https://prove2.me/submissions/7b9208dc-dfed-4121-9e30-09636e2d67c2

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_8c.hex_cf.Def_Development_EtaleCohomology_KummerTheory_BcHomIsPullback
import Theorems.hex_d8.hex_74.Thm_LateralTheory_KummerTheory_BCPf_bcHom_fst
import Theorems.hex_8a.hex_c3.Thm_LateralTheory_KummerTheory_BCPf_bcHom_snd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] LateralTheory.KummerTheory.BCPf.bcHom_fst

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.BCPf
open LateralTheory.KummerTheory.ContCut
namespace LateralTheory.KummerTheory.BCPf
theorem _root_.solution {U X : Scheme.{0}} {R A : CommRingCat.{0}} (f : U ⟶ X) (p : X ⟶ Spec R) (r : U ⟶ Spec R)
    (e : f ≫ p = r) (s : R ⟶ A) :
    IsPullback (bcHom f p r e s) (pullback.fst r (Spec.map s)) (pullback.fst p (Spec.map s)) f := by
  have big : IsPullback (bcHom f p r e s ≫ pullback.snd p (Spec.map s)) (pullback.fst r (Spec.map s))
      (Spec.map s) (f ≫ p) := by
    rw [bcHom_snd, e]; exact (IsPullback.of_hasPullback r (Spec.map s)).flip
  exact IsPullback.of_right big (bcHom_fst f p r e s) (IsPullback.of_hasPullback p (Spec.map s)).flip
end LateralTheory.KummerTheory.BCPf
