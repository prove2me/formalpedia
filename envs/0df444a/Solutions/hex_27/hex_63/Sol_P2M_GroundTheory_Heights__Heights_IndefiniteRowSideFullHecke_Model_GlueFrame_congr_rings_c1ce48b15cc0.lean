-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_rings_c1ce48b15cc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:37:14.985134+00:00
-- url     : https://prove2.me/submissions/efce615b-44cb-441e-82d5-0e842906218a

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {X : Scheme.{0}} {ι : Type}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
namespace GlueFrame
theorem _root_.solution (U : X.Opens) (f : X ⟶ Spec (.of ℤ)) (R : ι → CommRingCat.{0})
    {c c' : ∀ p, CommRingCat.of ℤ ⟶ R p} (hc : c = c') {G : Scheme.{0}} (t : G ⟶ U)
    (r : ∀ p, G ⟶ pullback f (Spec.map (c p))) (r' : ∀ p, G ⟶ pullback f (Spec.map (c' p)))
    (hr₁ : ∀ p, r p ≫ pullback.fst _ _ = r' p ≫ pullback.fst _ _)
    (hr₂ : ∀ p, r p ≫ pullback.snd _ _ = r' p ≫ pullback.snd _ _)
    (h : ∀ p, t ≫ U.ι = r p ≫ pullback.fst _ _) (h' : ∀ p, t ≫ U.ι = r' p ≫ pullback.fst _ _) :
    GlueFrame U (fun p => pullback f (Spec.map (c p))) (fun _ => pullback.fst _ _) t r h ↔
      GlueFrame U (fun p => pullback f (Spec.map (c' p))) (fun _ => pullback.fst _ _) t r' h' := by
  subst hc
  obtain rfl : r = r' := funext fun p => pullback.hom_ext (hr₁ p) (hr₂ p)
  rfl
end GlueFrame
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
