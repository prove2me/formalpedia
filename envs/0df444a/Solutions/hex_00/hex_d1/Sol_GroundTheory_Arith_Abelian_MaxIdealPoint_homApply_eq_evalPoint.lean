-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.MaxIdealPoint.homApply_eq_evalPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:49.7862+00:00
-- url     : https://prove2.me/submissions/9141a9d8-546d-4fed-bde0-d17afbcf561e

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing GroundTheory.LocalField.FormalGroup
variable {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
open GroundTheory.Arith.Abelian.MaxIdealPoint
variable {F G H : FormalGroup 𝒪}
namespace GroundTheory.Arith.Abelian.MaxIdealPoint
theorem _root_.solution (f : Hom F F) (x : MaxIdealPoint F) :
    homApply f x = evalPoint (fun _ : Unit => x) (f.apply (pointVar ())) := by
  apply ext
  change _ = psEvalAt (PowerSeries.subst (MvPowerSeries.X () : MvPowerSeries Unit 𝒪)
    f.toPowerSeries) fun _ => x.val
  rw [psEvalAt_powerSeries_subst (PowerSeries.HasSubst.X ()) _ fun _ => x.val_mem, psEvalAt_X]
  rfl
end GroundTheory.Arith.Abelian.MaxIdealPoint
