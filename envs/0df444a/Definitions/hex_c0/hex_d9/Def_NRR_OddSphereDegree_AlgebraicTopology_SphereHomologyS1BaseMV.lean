-- Prove2me | Definitions.hex_c0.hex_d9.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereHomologyS1BaseMV
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SphereHomologyS1BaseMV
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:18:33.094534+00:00
-- url     : https://prove2.me/theorems/c0d974a6-9c99-519c-a0d5-ea5fd4c20eb7
-- title:
--   Sphere Homology S1 Base MV
-- statement:
--   Definitions and structural lemmas for Sphere Homology S1 Base MV, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SphereHomologyS1BaseMV.lean

import Definitions.hex_7a.hex_cf.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereHomologyMVStep
import Definitions.hex_ae.hex_02.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0PathConnected
import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris
import Mathlib
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_fe.hex_fa.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompLinear_zero
import Theorems.hex_78.hex_ac.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_zero
import Theorems.hex_7f.hex_a3.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineConeContinuousMap_apply
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_b2.hex_12.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivLinear_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_2a.hex_48.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_f_n
import Theorems.hex_f5.hex_96.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterChainMap_zero
import Theorems.hex_d7.hex_ef.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyLinearMap_zero
import Theorems.hex_1d.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_constSimplex0_continuousMap
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_db.hex_ec.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_affineSummandSimplex
import Theorems.hex_ef.hex_f3.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_barycentricSubdivSimplex
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_13.hex_5f.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_zero
import Theorems.hex_d8.hex_99.Thm_SphereOddDegree_H0aug_natural
import Theorems.hex_62.hex_66.Thm_SphereOddDegree_SphereOrientationPos_degree_id
import Theorems.hex_af.hex_20.Thm_SphereOddDegree_SphereOrientation_degree_id
import Theorems.hex_47.hex_47.Thm_SphereOddDegree_SphereSuspensionTower_isoSucc_zero
import Theorems.hex_ff.hex_2a.Thm_SphereOddDegree_SphereSuspensionTower_orientation_iso
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_37.hex_62.Thm_SphereOddDegree_aug_generator
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_fa.hex_1d.Thm_SphereOddDegree_degreeOfIso_id
import Theorems.hex_b7.hex_8b.Thm_SphereOddDegree_degreeRingEquivOfIso_apply
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_fe.hex_26.Thm_SphereOddDegree_isZero_subChainComplex_homology_of_contractible
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
import Theorems.hex_5c.hex_d6.Thm_SphereOddDegree_smallChainsInclusion_f_apply
import Theorems.hex_9e.hex_55.Thm_SphereOddDegree_subChainToSmall_f_apply
import Theorems.hex_79.hex_e8.Thm_SphereOddDegree_subH0aug_natural_inclusion
import Theorems.hex_78.hex_ba.Thm_SphereOddDegree_surjective_H0aug
import Theorems.hex_c1.hex_af.Thm_SphereOddDegree_toTopCatSphereMap_apply
import Theorems.hex_aa.hex_91.Thm_SphereOddDegree_toTopCatSphereMap_id
import Theorems.hex_6c.hex_5a.Thm_SphereOddDegree_topCatSphereHomeomorph_apply
import Theorems.hex_a2.hex_16.Thm_SphereOddDegree_topCatSphereHomeomorph_symm_apply
import Theorems.hex_94.hex_48.Thm_SphereOddDegree_topCatSphereIso_hom_apply
import Theorems.hex_c0.hex_dd.Thm_SphereOddDegree_topCatSphereIso_inv_apply
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompLinear_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineConeContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivLinear_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterChainMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyLinearMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.constSimplex0_continuousMap
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_affineSummandSimplex
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_barycentricSubdivSimplex
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero
attribute [local simp] SphereOddDegree.SphereOrientation.degree_id
attribute [local simp] SphereOddDegree.SphereOrientationPos.degree_id
attribute [local simp] SphereOddDegree.SphereSuspensionTower.isoSucc_zero
attribute [local simp] SphereOddDegree.SphereSuspensionTower.orientation_iso
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.aug_generator
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.degreeOfIso_id
attribute [local simp] SphereOddDegree.degreeRingEquivOfIso_apply
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local simp] SphereOddDegree.proj_apply
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id
attribute [local simp] SphereOddDegree.smallChainsInclusion_f_apply
attribute [local simp] SphereOddDegree.subChainToSmall_f_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_id
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_apply
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_symm_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_hom_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_inv_apply


set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open CategoryTheory AlgebraicTopology Limits TopologicalSpace
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
namespace SphereOddDegree
abbrev circleTop : TopCat.{0} := sphereSpace 0
abbrev circU : Opens circleTop := upperOpens 0
abbrev circV : Opens circleTop := lowerOpens 0
theorem circUV_top : circU ⊔ circV = ⊤ := upperOpens_sup_lowerOpens 0
abbrev circBand : Set circleTop := (circU : Set circleTop) ∩ (circV : Set circleTop)
abbrev circF0 :
    (subChainComplex ℤ circleTop circBand).homology 0 ⟶
      (subChainComplex ℤ circleTop (circU : Set circleTop) ⊞
        subChainComplex ℤ circleTop (circV : Set circleTop)).homology 0 :=
  HomologicalComplex.homologyMap (mvShortComplex ℤ circU circV circUV_top).f 0
instance instNonemptySphere0 : Nonempty (Sphere 0) :=
  ⟨⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.norm_eq]⟩⟩
theorem linearEquiv_int_of_finrank_one {N : Type} [AddCommGroup N] [Module ℤ N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (h : Module.finrank ℤ N = 1) :
    Nonempty (N ≃ₗ[ℤ] ℤ) := by
  have := ( Module.finBasis ℤ N );
  rw [ h ] at this; exact ⟨ this.equivFun.trans ( LinearEquiv.ofFinrankEq _ _ <| by simp +decide [ h ] ) ⟩ ;
theorem ker_linearEquiv_int_of_finrank_two {M : Type} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (hM : Module.finrank ℤ M = 2)
    (g : M →ₗ[ℤ] ℤ) (hg : Function.Surjective g) :
    Nonempty (↥(LinearMap.ker g) ≃ₗ[ℤ] ℤ) := by
  -- There is a ℤ-module instance diamond on `↥(ker g)` (`Submodule.module` vs
  -- `AddCommGroup.toIntModule`); we work with `Submodule.module` and bridge with
  -- `Subsingleton.elim` at the end.
  have key : @Module.finrank ℤ ↥(LinearMap.ker g) _ _ (LinearMap.ker g).module = 1 := by
    letI : Module ℤ ↥(LinearMap.ker g) := (LinearMap.ker g).module
    letI : Module ℤ (M ⧸ LinearMap.ker g) := Submodule.Quotient.module _
    haveI hfin : Module.Finite ℤ ↥(LinearMap.ker g) :=
      Module.Finite.of_fg (IsNoetherian.noetherian (LinearMap.ker g))
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker g)
    have hq := (g.quotKerEquivOfSurjective hg).finrank_eq
    rw [Module.finrank_self] at hq
    rw [hq, hM] at h1
    omega
  letI : Module ℤ ↥(LinearMap.ker g) := (LinearMap.ker g).module
  haveI hfin : Module.Finite ℤ ↥(LinearMap.ker g) :=
    Module.Finite.of_fg (IsNoetherian.noetherian (LinearMap.ker g))
  haveI hfree : Module.Free ℤ ↥(LinearMap.ker g) :=
    Module.free_of_finite_type_torsion_free'
  obtain ⟨e⟩ := linearEquiv_int_of_finrank_one key
  exact ⟨(Subsingleton.elim (LinearMap.ker g).module
    (AddCommGroup.toIntModule ↥(LinearMap.ker g))) ▸ e⟩
theorem sphere0_equiv_fin2 : Nonempty (Sphere 0 ≃ Fin 2) := by
  refine' ⟨ _ ⟩;
  refine' Equiv.ofBijective ( fun x => if x = ⟨ EuclideanSpace.single 0 1, by norm_num [ EuclideanSpace.norm_eq ] ⟩ then 0 else 1 ) ⟨ _, _ ⟩;
  · intro x y hxy;
    cases sphere_zero_eq_or_neg x ⟨ EuclideanSpace.single 0 1, by norm_num [ EuclideanSpace.norm_eq ] ⟩ <;> cases sphere_zero_eq_or_neg y ⟨ EuclideanSpace.single 0 1, by norm_num [ EuclideanSpace.norm_eq ] ⟩ <;> aesop;
  · intro x;
    fin_cases x <;> simp +decide;
    refine' ⟨ EuclideanSpace.single 0 ( -1 ), _, _ ⟩ <;> norm_num;
    exact ne_of_apply_ne ( fun x => x 0 ) ( by norm_num )
theorem h0_sphere0_free_finrank :
    Module.Free ℤ ((singularChainComplex ℤ (TopCat.of (Sphere 0))).homology 0) ∧
    Module.Finite ℤ ((singularChainComplex ℤ (TopCat.of (Sphere 0))).homology 0) ∧
    Module.finrank ℤ ((singularChainComplex ℤ (TopCat.of (Sphere 0))).homology 0) = 2 := by
  refine' ⟨ _, _, _ ⟩;
  · have := AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace ( ModuleCat ℤ ) ( ModuleCat.of ℤ ℤ ) ( TopCat.of ( Sphere 0 ) );
    have := this.toLinearEquiv;
    exact Module.Free.of_equiv this.symm;
  · have := singularHomologyFunctorZeroOfTotallyDisconnectedSpace ( ModuleCat ℤ ) ( ModuleCat.of ℤ ℤ ) ( TopCat.of ( Sphere 0 ) );
    have := this.toLinearEquiv;
    exact Module.Finite.of_surjective this.symm.toLinearMap this.symm.surjective;
  · obtain ⟨ e ⟩ := sphere0_equiv_fin2;
    have h_iso : (singularChainComplex ℤ (TopCat.of (Sphere 0))).homology 0 ≅ ModuleCat.of ℤ (DirectSum (Sphere 0) (fun _ => ℤ)) := by
      have hi := singularHomologyFunctorZeroOfTotallyDisconnectedSpace
        (ModuleCat ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of (Sphere 0))
      change (singularChainComplex ℤ (TopCat.of (Sphere 0))).homology 0 ≅ _ at hi
      exact hi ≪≫ ModuleCat.coprodIsoDirectSum _
    convert LinearEquiv.finrank_eq ( h_iso.toLinearEquiv ) using 1;
    simp +decide [ Module.finrank ];
    rw [ Cardinal.mk_congr e ] ; norm_num
theorem reducedH0_sphere0_iso :
    Nonempty (kernel (H0aug (TopCat.of (Sphere 0))) ≅ ModuleCat.of ℤ ℤ) := by
  obtain ⟨hFree, hFin, hrank⟩ := h0_sphere0_free_finrank
  haveI := hFree
  haveI := hFin
  obtain ⟨e⟩ := ker_linearEquiv_int_of_finrank_two hrank
    (ModuleCat.Hom.hom (H0aug (TopCat.of (Sphere 0)))) (surjective_H0aug _)
  -- Use the isomorphism from the kernel to the integers to construct the desired isomorphism.
  apply Nonempty.intro;
  refine' CategoryTheory.Iso.trans _ ( LinearEquiv.toModuleIso e );
  convert ModuleCat.kernelIsoKer _;
  exact Subsingleton.elim _ _
theorem kerBand_iso :
    Nonempty (kernel (subH0aug circleTop circBand) ≅ ModuleCat.of ℤ ℤ) := by
  have hnat : (singularHomologyℤ_isoOfHomotopyEquivSpace 0 (sphereBandHomotopyEquiv 0)).hom
      ≫ H0aug (TopCat.of (Sphere 0)) = H0aug (TopCat.of ↑(sphereBand 0)) :=
    H0aug_natural (TopCat.ofHom (sphereBandHomotopyEquiv 0).toFun)
  refine ⟨?_⟩
  refine kernelIsIsoComp (subspaceHomologyIsoℤ circleTop circBand 0).hom
    (H0aug (TopCat.of circBand)) ≪≫ ?_
  refine kernelIsoOfEq hnat.symm ≪≫ ?_
  exact kernelIsIsoComp (singularHomologyℤ_isoOfHomotopyEquivSpace 0 (sphereBandHomotopyEquiv 0)).hom
    (H0aug (TopCat.of (Sphere 0))) ≪≫ reducedH0_sphere0_iso.some
theorem biprod_homology_zero_iff
    (y : (subChainComplex ℤ circleTop (circU : Set circleTop) ⊞
      subChainComplex ℤ circleTop (circV : Set circleTop)).homology 0) :
    y = 0 ↔
      (HomologicalComplex.homologyMap (biprod.fst :
          (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0) y = 0
        ∧ (HomologicalComplex.homologyMap (biprod.snd :
          (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0) y = 0 := by
  constructor
  · rintro rfl
    exact ⟨map_zero _, map_zero _⟩
  · rintro ⟨h1, h2⟩
    have htot :
        (biprod.fst : (subChainComplex ℤ circleTop (circU : Set circleTop)
            ⊞ subChainComplex ℤ circleTop (circV : Set circleTop)) ⟶ _) ≫ biprod.inl
          + (biprod.snd : _ ⟶ _) ≫ biprod.inr
          = 𝟙 (subChainComplex ℤ circleTop (circU : Set circleTop)
            ⊞ subChainComplex ℤ circleTop (circV : Set circleTop)) := biprod.total
    have hmap := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) htot
    simp only [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_id] at hmap
    have hy := congrArg (fun ψ => ψ y) hmap
    change
      ModuleCat.Hom.hom (HomologicalComplex.homologyMap (biprod.inl :
          subChainComplex ℤ circleTop (circU : Set circleTop) ⟶ _) 0)
          (ModuleCat.Hom.hom (HomologicalComplex.homologyMap (biprod.fst :
            (subChainComplex ℤ circleTop (circU : Set circleTop) ⊞
              subChainComplex ℤ circleTop (circV : Set circleTop)) ⟶ _) 0) y) +
        ModuleCat.Hom.hom (HomologicalComplex.homologyMap (biprod.inr :
          subChainComplex ℤ circleTop (circV : Set circleTop) ⟶ _) 0)
          (ModuleCat.Hom.hom (HomologicalComplex.homologyMap (biprod.snd :
            (subChainComplex ℤ circleTop (circU : Set circleTop) ⊞
              subChainComplex ℤ circleTop (circV : Set circleTop)) ⟶ _) 0) y) = y at hy
    rw [h1, h2, map_zero, map_zero] at hy
    exact hy.symm.trans (add_zero _)
theorem kerF0_iso_kerBand :
    Nonempty (kernel circF0 ≅ kernel (subH0aug circleTop circBand)) := by
  haveI := isIso_subH0aug circleTop (circU : Set circleTop)
  haveI := isIso_subH0aug circleTop (circV : Set circleTop)
  have hUeq : HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0
      ≫ subH0aug circleTop (circU : Set circleTop) = subH0aug circleTop circBand :=
    subH0aug_natural_inclusion circleTop circBand (circU : Set circleTop) Set.inter_subset_left
  have hVeq : HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0
      ≫ subH0aug circleTop (circV : Set circleTop) = subH0aug circleTop circBand :=
    subH0aug_natural_inclusion circleTop circBand (circV : Set circleTop) Set.inter_subset_right
  have hfst : circF0 ≫ HomologicalComplex.homologyMap
      (biprod.fst : (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0
      = HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0 := by
    change HomologicalComplex.homologyMap (mvLeftChainMap ℤ circU circV circUV_top) 0 ≫ _ = _
    rw [← HomologicalComplex.homologyMap_comp]
    simp [mvLeftChainMap]
  have hsnd : circF0 ≫ HomologicalComplex.homologyMap
      (biprod.snd : (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0
      = -(HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0) := by
    change HomologicalComplex.homologyMap (mvLeftChainMap ℤ circU circV circUV_top) 0 ≫ _ = _
    rw [← HomologicalComplex.homologyMap_comp]
    simp [mvLeftChainMap, HomologicalComplex.homologyMap_neg]
  have hinjU : Function.Injective (ModuleCat.Hom.hom (subH0aug circleTop (circU : Set circleTop))) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hinjV : Function.Injective (ModuleCat.Hom.hom (subH0aug circleTop (circV : Set circleTop))) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hUx : ∀ z, (subH0aug circleTop (circU : Set circleTop))
      ((HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0) z)
      = subH0aug circleTop circBand z := by
    intro z
    have h : (HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0
        ≫ subH0aug circleTop (circU : Set circleTop)) z = subH0aug circleTop circBand z :=
      congrArg (fun ψ => ψ z) hUeq
    rwa [CategoryTheory.comp_apply] at h
  have hVx : ∀ z, (subH0aug circleTop (circV : Set circleTop))
      ((HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0) z)
      = subH0aug circleTop circBand z := by
    intro z
    have h : (HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0
        ≫ subH0aug circleTop (circV : Set circleTop)) z = subH0aug circleTop circBand z :=
      congrArg (fun ψ => ψ z) hVeq
    rwa [CategoryTheory.comp_apply] at h
  have hfx : ∀ z, (HomologicalComplex.homologyMap (biprod.fst :
      (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0)
      (circF0 z) = (HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0) z := by
    intro z
    have h : (circF0 ≫ HomologicalComplex.homologyMap (biprod.fst :
        (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0) z
        = (HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0) z :=
      congrArg (fun ψ => ψ z) hfst
    rwa [CategoryTheory.comp_apply] at h
  have hsx : ∀ z, (HomologicalComplex.homologyMap (biprod.snd :
      (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0)
      (circF0 z) = -((HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0) z) := by
    intro z
    have h : (circF0 ≫ HomologicalComplex.homologyMap (biprod.snd :
        (subChainComplex ℤ circleTop ↑circU ⊞ subChainComplex ℤ circleTop ↑circV) ⟶ _) 0) z
        = (-(HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0)) z :=
      congrArg (fun ψ => ψ z) hsnd
    rw [CategoryTheory.comp_apply] at h
    refine h.trans ?_
    simp
  have hker : LinearMap.ker (ModuleCat.Hom.hom circF0)
      = LinearMap.ker (ModuleCat.Hom.hom (subH0aug circleTop circBand)) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hcx : circF0 x = 0 := hx
      show subH0aug circleTop circBand x = 0
      rw [← hUx x, ← hfx x, hcx, map_zero, map_zero]
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hbandx : subH0aug circleTop circBand x = 0 := hx
      have hax : (HomologicalComplex.homologyMap (mvInclUV_U ℤ circU circV) 0) x = 0 := by
        apply hinjU; rw [map_zero, hUx x, hbandx]
      have hbx : (HomologicalComplex.homologyMap (mvInclUV_V ℤ circU circV) 0) x = 0 := by
        apply hinjV; rw [map_zero, hVx x, hbandx]
      show circF0 x = 0
      refine (biprod_homology_zero_iff (circF0 x)).mpr ⟨?_, ?_⟩
      · rw [hfx x, hax]
      · rw [hsx x, hbx, neg_zero]
  exact ⟨ModuleCat.kernelIsoKer circF0 ≪≫ eqToIso (by rw [hker]) ≪≫
    (ModuleCat.kernelIsoKer (subH0aug circleTop circBand)).symm⟩
theorem sphereH1_iso_kerF0 :
    Nonempty (sphereTopHomologyℤ 1 ≅ kernel circF0) := by
  refine ⟨(sphereModelHomologyIso 1 1).trans
    ((smallChains_homologyIso ℤ (TopCat.of (Sphere 1))
      (twoSetCover circU circV circUV_top) 1).symm.trans ?_)⟩
  have hδ_mono : Mono ( (mvShortExact ℤ circU circV circUV_top).δ 1 0 (by simp [ComplexShape.down_Rel]) ) := by
    have hδ_mono : IsZero ( (mvShortComplex ℤ circU circV circUV_top).X₂.homology 1 ) := by
      apply isZero_mvX₂_homology;
      · convert isZero_subChainComplex_homology_of_contractible circleTop ( ↑circU ) 1 ( by norm_num ) using 1;
      · apply isZero_subChainComplex_homology_of_contractible circleTop (lowerOpens 0) 1 (by norm_num);
    have := ( mvShortExact ℤ circU circV circUV_top ).homology_exact₃ 1 0 ( by simp [ ComplexShape.down_Rel ] );
    convert this.mono_g;
    simp +decide [ hδ_mono.eq_of_src ];
    exact Or.inl ( hδ_mono.eq_of_src _ _ );
  have hexact := (mvShortExact ℤ circU circV circUV_top).homology_exact₁ 1 0
    (by simp [ComplexShape.down_Rel])
  exact hexact.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)
theorem sphereTopHomology_one_iso_nonempty :
    Nonempty (sphereTopHomologyℤ 1 ≅ ModuleCat.of ℤ ℤ) :=
  ⟨(sphereH1_iso_kerF0).some ≪≫ (kerF0_iso_kerBand).some ≪≫ (kerBand_iso).some⟩
def sphereTopHomologyIso_one : SphereTopHomologyIso 1 :=
  (sphereTopHomology_one_iso_nonempty).some
end SphereOddDegree


