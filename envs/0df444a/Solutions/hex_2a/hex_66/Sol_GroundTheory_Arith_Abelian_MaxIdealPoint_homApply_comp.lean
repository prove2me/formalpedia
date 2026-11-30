-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.MaxIdealPoint.homApply_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:06:03.522072+00:00
-- url     : https://prove2.me/submissions/103a5dca-0829-4e96-8d8d-725c623bf3da

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
import Theorems.hex_45.hex_5a.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_val_homApply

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
theorem _root_.solution (g : Hom G H) (f : Hom F G) (x : MaxIdealPoint F) :
    homApply (g.comp f) x = homApply g (homApply f x) := by
  apply ext
  rw [val_homApply, Hom.toPowerSeries_comp, psEvalAt_powerSeries_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero' f.constantCoeff_eq_zero) _ fun _ => x.val_mem]
  rfl
end GroundTheory.Arith.Abelian.MaxIdealPoint
