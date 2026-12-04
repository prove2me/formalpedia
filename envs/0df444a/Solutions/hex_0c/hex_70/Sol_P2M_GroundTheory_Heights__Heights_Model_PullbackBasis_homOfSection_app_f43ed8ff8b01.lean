-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_app_f43ed8ff8b01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:02:04.256246+00:00
-- url     : https://prove2.me/submissions/ba302f80-3309-415f-bf9b-5c565fbf9372

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_0e.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unitFn_eq_smul_e84c3d782c9a
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Model.PullbackBasis
variable {X : Scheme.{u}}
namespace GroundTheory.Heights₂.Heights.Model.PullbackBasis
theorem _root_.solution (N : X.Modules) {W : X.Opens} (hW : ⊤ ≤ W) (t : Γ(N, W)) (V : X.Opens)
    (r : Γ(X, V)) :
    (homOfSection N hW t).app V (unitFn V r) =
      r • (N.presheaf.map (homOfLE (le_top.trans hW : V ≤ W)).op).hom t := by
  have e : (homOfSection N hW t).app V (unitFn V 1) =
      (N.presheaf.map (homOfLE (le_top.trans hW : V ≤ W)).op).hom t := by
    have hs := congrArg (fun x : N.val.sections => x.val (op V))
      ((SheafOfModules.unitHomEquiv N).apply_symm_apply (sectionOf N hW t))
    exact hs
  rw [← e, ← Scheme.Modules.Hom.app_smul, ← unitFn_eq_smul]
end GroundTheory.Heights₂.Heights.Model.PullbackBasis
