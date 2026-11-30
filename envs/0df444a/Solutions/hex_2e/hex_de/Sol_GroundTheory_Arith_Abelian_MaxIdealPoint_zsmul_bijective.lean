-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.MaxIdealPoint.zsmul_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:24:22.46514+00:00
-- url     : https://prove2.me/submissions/7ae6e24d-f2e4-4832-8c8b-8dadcd0974d3

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
import Theorems.hex_2a.hex_66.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_homApply_comp
import Theorems.hex_3a.hex_e3.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_homApply_id
import Theorems.hex_bf.hex_8d.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_homApply_intCast
import Theorems.hex_62.hex_4b.Thm_GroundTheory_LocalField_FormalGroup_linearCoeff_apply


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
theorem _root_.solution [F.IsComm] {n : ℤ} (hn : IsUnit (n : 𝒪)) :
    Function.Bijective fun x : MaxIdealPoint F => n • x := by
  have hc : IsUnit (PowerSeries.coeff 1 (n : Hom F F).toPowerSeries) := by
    rw [← linearCoeff_apply, map_intCast]
    exact hn
  set e := Iso.ofIsUnit (n : Hom F F) hc
  have he : e.hom = (n : Hom F F) := rfl
  refine Function.bijective_iff_has_inverse.2 ⟨homApply e.inv, fun x => ?_, fun y => ?_⟩
  · change homApply e.inv (n • x) = x
    rw [← homApply_intCast, ← he, ← homApply_comp, e.inv_comp_hom, homApply_id]
  · change n • homApply e.inv y = y
    rw [← homApply_intCast, ← he, ← homApply_comp, e.hom_comp_inv, homApply_id]
end GroundTheory.Arith.Abelian.MaxIdealPoint
