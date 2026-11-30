-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pullback_comp_map_dff8a1e31551
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:45.245436+00:00
-- url     : https://prove2.me/submissions/3f84a4f3-48ca-490e-872f-04be8b25a09b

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
variable {X : Scheme.{0}} {ι : Type} (U : X.Opens) (Xp : ι → Scheme.{0}) (q : ∀ p, Xp p ⟶ X)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
theorem _root_.solution {G A D : Scheme.{0}} (ψ : G ⟶ A) (r : A ⟶ D) {M N : D.Modules}
    (x : M ⟶ N) : (Scheme.Modules.pullback (ψ ≫ r)).map x =
      (Scheme.Modules.pullbackComp ψ r).inv.app M ≫
        (Scheme.Modules.pullback ψ).map ((Scheme.Modules.pullback r).map x) ≫
          (Scheme.Modules.pullbackComp ψ r).hom.app N := by
  rw [← Functor.comp_map (Scheme.Modules.pullback r) (Scheme.Modules.pullback ψ),
    (Scheme.Modules.pullbackComp ψ r).hom.naturality x]
  simp
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
