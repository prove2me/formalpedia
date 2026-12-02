-- Prove2me | solution 1 for LateralTheory.E.PointwisePf.pc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:16:11.28816+00:00
-- url     : https://prove2.me/submissions/09f422da-8650-45d9-941d-00b018c00f2f

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_3b.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_PointwisePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.PointwisePf
namespace LateralTheory.E.PointwisePf
theorem _root_.solution (q : ℕ) (i m : ℤ) {X Y Z : CommRingCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (v : H (ZMod q) (sch.obj (Spec X)) (tw q i) m) :
    pull _ (sch.map (Spec.map g)) (tw q i) m (pull _ (sch.map (Spec.map f)) (tw q i) m v) =
      pull _ (sch.map (Spec.map (f ≫ g))) (tw q i) m v := by
  rw [Spec.map_comp, Functor.map_comp, pull_comp]
end LateralTheory.E.PointwisePf
