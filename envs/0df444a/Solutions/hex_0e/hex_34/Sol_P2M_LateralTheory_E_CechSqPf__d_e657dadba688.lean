-- Prove2me | solution 1 for P2M_LateralTheory_E_CechSqPf__d_e657dadba688
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:23:32.849612+00:00
-- url     : https://prove2.me/submissions/07c6e1a2-8e00-460b-99d5-c3ff4ebe6b9a

import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
import Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescIntPf LateralTheory.E.CechSqPf
open LateralTheory LateralTheory.E LateralTheory.E.CechSqPf
variable {C D : CommRingCat.{0}} (g : C ⟶ D) {J : Type} [HasWidePushout C (fun _ : J => D) (fun _ => g)]
namespace LateralTheory.E.CechSqPf
theorem _root_.solution (j : J) {X : CommRingCat.{0}} (f : C ⟶ X) (fs : J → (D ⟶ X)) (w : ∀ j, g ≫ fs j = f) :
    WidePushout.ι (fun _ : J => g) j ≫ WidePushout.desc f fs w = fs j :=
  WidePushout.ι_desc (arrows := fun _ => g) (f := f) (fs := fs) (w := w) j
end LateralTheory.E.CechSqPf
