-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_inflation_H2__eq_zero_iff_0619baa182d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:08:18.839153+00:00
-- url     : https://prove2.me/submissions/5cd3a21d-03ba-47e0-9823-02ee608295e2

import Mathlib
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Theorems.hex_da.hex_e7.Thm_GroundTheory_ProfCoh_inhomogeneousCochains_d_one_apply
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_18.hex_3f.Thm_GroundTheory_ProfCoh_coe_coe_invariantsToQuotient
import Theorems.hex_d2.hex_0f.Thm_GroundTheory_ProfCoh_coe_cohomologyResInv_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_72.hex_78.Thm_GroundTheory_ProfCoh_coe_galTowerKerEquiv_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_48.hex_c7.Thm_GroundTheory_ProfCoh_coe_unitsInvariant
import Theorems.hex_a7.hex_27.Thm_GroundTheory_ProfCoh_coe_unitsOfLE_hom_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_3d.hex_27.Thm_GroundTheory_ProfCoh_locallyConstantHomQZEquiv_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_67.hex_3b.Thm_GroundTheory_ProfCoh_unitsTowerHom_hom_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_84.hex_3b.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_inflationCochains_50da1d0c0695
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_35.hex_ba.Thm_P2M_GroundTheory_ProfCoh_inflation___b08847fa69f2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_coe_invariantsToQuotient
attribute [local simp] GroundTheory.ProfCoh.coe_cohomologyResInv_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galTowerKerEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_unitsInvariant
attribute [local simp] GroundTheory.ProfCoh.coe_unitsOfLE_hom_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.locallyConstantHomQZEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsTowerHom_hom_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology GroundTheory.GroupCoh IntermediateField
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (A : Rep.{u} k G) [IsDiscreteRep A] (U : OpenNormalSubgroup G)
    (z : cocycles₂ (A.quotientToInvariants (U : Subgroup G))) :
    (GroundTheory.ProfCoh.inflation A U 2).hom (H2π _ z) = 0 ↔
      ∃ f : G → A, IsLocallyConstant f ∧ ∀ g h : G,
        A.ρ g (f h) - f (g * h) + f g = (z ((g : G ⧸ (U : Subgroup G)), (h : G ⧸ (U : Subgroup G))) : A) := by
  change (GroundTheory.ProfCoh.inflation A U 2).hom ((groupCohomology.π _ 2).hom ((isoCocycles₂ _).inv z)) = 0 ↔ _
  rw [inflation_π]
  change ((cochainsComplex A).homologyπ 2).hom _ = 0 ↔ _
  rw [homologyπ_eq_zero_iff, CochainComplex.prev_nat_succ]
  have hR : ∀ v : Fin 2 → G, cochainOf A (((cochainsComplex A).iCycles 2).hom
      ((HomologicalComplex.cyclesMap (inflationCochains A U) 2) ((isoCocycles₂ _).inv z))) v =
        (z ((v 0 : G ⧸ (U : Subgroup G)), (v 1 : G ⧸ (U : Subgroup G))) : A) := by
    intro v
    have e := congrFun (cochainOf_cocycleι_cyclesMap_inflationCochains U A ((isoCocycles₂ _).inv z)) v
    refine e.trans ?_
    rw [isoCocycles₂_inv_comp_iCocycles_apply]
    rfl
  have hL : ∀ (w : (cochainsComplex A).X 1) (v : Fin 2 → G),
      cochainOf A (((cochainsComplex A).d 1 2).hom w) v =
        A.ρ (v 0) (cochainOf A w (fun _ => v 1)) - cochainOf A w (fun _ => v 0 * v 1) +
          cochainOf A w (fun _ => v 0) := by
    intro w v
    have e := congrFun (cochainOf_d (A := A) w) v
    exact e.trans (inhomogeneousCochains_d_one_apply A _ v)
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun g => cochainOf A w (fun _ => g),
      (isLocallyConstant_cochainOf w).comp_continuous (continuous_pi fun _ => continuous_id),
      fun g h => ?_⟩
    have e := congrArg (fun c => cochainOf A c ![g, h]) hw
    simp only at e
    rw [hL, hR] at e
    exact e
  · rintro ⟨f, hf, hfz⟩
    refine ⟨mkCochain A (fun v : Fin 1 → G => f (v 0)) (hf.comp_continuous (continuous_apply 0)), ?_⟩
    apply cochainOf_injective
    funext v
    rw [hL, hR]
    exact hfz (v 0) (v 1)
end GroundTheory.ProfCoh
