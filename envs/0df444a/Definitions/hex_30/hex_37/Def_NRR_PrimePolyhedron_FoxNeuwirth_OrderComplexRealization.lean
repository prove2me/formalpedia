-- Prove2me | Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:29:13.489421+00:00
-- url     : https://prove2.me/theorems/3037f5df-bbcd-52e2-ba03-92d0e936927f
-- title:
--   Order Complex Realization
-- statement:
--   Definitions and structural lemmas for Order Complex Realization, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexRealization.lean

import Mathlib
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Theorems.hex_b7.hex_a3.Thm_NRR_BarredPermutation_blockCount_relabel
import Theorems.hex_c8.hex_94.Thm_NRR_BarredPermutation_blockIndex_relabel
import Theorems.hex_9a.hex_c4.Thm_NRR_BarredPermutation_canonicalConfig_pts
import Theorems.hex_9b.hex_7d.Thm_NRR_BarredPermutation_dualDimension_relabel
import Theorems.hex_e3.hex_86.Thm_NRR_BarredPermutation_isFace_refl
import Theorems.hex_f5.hex_4f.Thm_NRR_BarredPermutation_isTop_relabel
import Theorems.hex_7f.hex_b0.Thm_NRR_BarredPermutation_isVertex_relabel
import Theorems.hex_5d.hex_c8.Thm_NRR_BarredPermutation_orientationSign_ne_zero
import Theorems.hex_ef.hex_89.Thm_NRR_BarredPermutation_orientationSign_sq
import Theorems.hex_b4.hex_3d.Thm_NRR_BarredPermutation_orientationTransport_sq
import Theorems.hex_2f.hex_d8.Thm_NRR_BarredPermutation_prime_smul_def
import Theorems.hex_0d.hex_32.Thm_NRR_BarredPermutation_sameBlock_relabel
import Theorems.hex_3f.hex_cc.Thm_NRR_BodySpace_full_body_area
import Theorems.hex_08.hex_d0.Thm_NRR_BodySpace_full_body_carrier
import Theorems.hex_ad.hex_be.Thm_NRR_BodySpace_parentAt_body_area
import Theorems.hex_d9.hex_0a.Thm_NRR_BodySpace_parentAt_body_carrier
import Theorems.hex_7f.hex_15.Thm_NRR_BodySpace_toGeometryConvexBody_area
import Theorems.hex_f3.hex_40.Thm_NRR_BodySpace_toGeometryConvexBody_carrier
import Theorems.hex_c1.hex_6d.Thm_NRR_Config_continuous_relabel
import Theorems.hex_4a.hex_84.Thm_NRR_Config_continuous_smul
import Theorems.hex_2b.hex_ad.Thm_NRR_Config_smul_def
import Theorems.hex_63.hex_47.Thm_NRR_ConvexSubbody_body_carrier
import Theorems.hex_8c.hex_c7.Thm_NRR_ConvexSubbody_coe_to_set
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_11.hex_36.Thm_NRR_ConvexSubbody_toNonemptyCompacts_carrier
import Theorems.hex_7c.hex_42.Thm_NRR_ConvexSubbody_widthFunction_def
import Theorems.hex_26.hex_43.Thm_NRR_EMP_NormalizedWeightSpace_coe_zero
import Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
import Theorems.hex_e9.hex_14.Thm_NRR_EMP_VariableBody_WeightBox_ext
import Theorems.hex_05.hex_60.Thm_NRR_EMP_VariableBody_WeightBox_valContinuous_apply
import Theorems.hex_82.hex_ba.Thm_NRR_EMP_VariableBody_areaVec_apply
import Theorems.hex_8e.hex_e4.Thm_NRR_EMP_VariableBody_canonicalCell_carrier
import Theorems.hex_69.hex_1b.Thm_NRR_EMP_VariableBody_cellArea_def
import Theorems.hex_76.hex_84.Thm_NRR_EMP_VariableBody_cellSet_def
import Theorems.hex_61.hex_6b.Thm_NRR_EMP_VariableBody_child_body
import Theorems.hex_00.hex_ec.Thm_NRR_EMP_VariableBody_normalizedWeightBox_coe
import Theorems.hex_3b.hex_bb.Thm_NRR_EMP_VariableBody_solidBody_area
import Theorems.hex_f8.hex_f3.Thm_NRR_EMP_VariableBody_solidBody_carrier
import Theorems.hex_22.hex_2f.Thm_NRR_EMP_addConstWeight_apply
import Theorems.hex_54.hex_c8.Thm_NRR_EMP_areaDeviation_apply
import Theorems.hex_77.hex_1c.Thm_NRR_EMP_areaVec_apply
import Theorems.hex_8c.hex_5b.Thm_NRR_EMP_augmentedAreaDeviation_apply
import Theorems.hex_b2.hex_7c.Thm_NRR_EMP_equalAreaTarget_apply
import Theorems.hex_d7.hex_44.Thm_NRR_EMP_normalizeWeight_apply
import Theorems.hex_6a.hex_ce.Thm_NRR_EMP_normalizedAreaDeviation_coe
import Theorems.hex_51.hex_c3.Thm_NRR_EMP_powerPartitionPerimeterVec_apply
import Theorems.hex_94.hex_7d.Thm_NRR_EMP_powerPartitionPiece_carrier
import Theorems.hex_fb.hex_4a.Thm_NRR_EMP_weightSum_zero
import Theorems.hex_05.hex_ec.Thm_NRR_FoxNeuwirthOrderComplex_FaceMap_comp_apply
import Theorems.hex_47.hex_01.Thm_NRR_FoxNeuwirthOrderComplex_FaceMap_id_apply
import Theorems.hex_6d.hex_fd.Thm_NRR_FoxNeuwirthOrderComplex_Realization_chainSupported
import Theorems.hex_48.hex_fc.Thm_NRR_FoxNeuwirthOrderComplex_Realization_nonneg
import Theorems.hex_bd.hex_65.Thm_NRR_FoxNeuwirthOrderComplex_Realization_sum_eq_one
import Theorems.hex_6a.hex_e2.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_apply
import Theorems.hex_4f.hex_17.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_apply_of_ne
import Theorems.hex_b2.hex_cb.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_self
import Theorems.hex_10.hex_aa.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_restrict_apply
import Theorems.hex_4a.hex_0e.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_restrict_comp
import Theorems.hex_f2.hex_05.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_restrict_id
import Theorems.hex_95.hex_4e.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_support_nonempty
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_98.hex_db.Thm_NRR_Geometry_ConvexBody_coe_interHalfspace
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_0d.hex_27.Thm_NRR_Geometry_ConvexBody_cutLowerClosed_carrier
import Theorems.hex_04.hex_89.Thm_NRR_Geometry_ConvexBody_cutUpperClosed_carrier
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_bb.hex_b1.Thm_NRR_Geometry_ConvexBody_mem_cutLowerClosed
import Theorems.hex_3a.hex_33.Thm_NRR_Geometry_ConvexBody_mem_cutUpperClosed
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_1e.hex_b5.Thm_NRR_Geometry_ConvexBody_mem_imageLinearIsometryEquiv
import Theorems.hex_3d.hex_04.Thm_NRR_Geometry_ConvexBody_mem_neg
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_20.hex_c2.Thm_NRR_Geometry_ConvexBody_neg_carrier
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_3f.hex_99.Thm_NRR_Geometry_ConvexBody_supportFunction_neg_body
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
import Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_cc.hex_35.Thm_NRR_Geometry_ConvexBody_widthFunction_scalePos_body
import Theorems.hex_44.hex_25.Thm_NRR_Geometry_ConvexBody_widthFunction_translate
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_e0.hex_0c.Thm_NRR_Geometry_planarPerimeter_neg
import Theorems.hex_06.hex_e3.Thm_NRR_Geometry_planarPerimeter_scalePos
import Theorems.hex_60.hex_60.Thm_NRR_Geometry_planarPerimeter_translate
import Theorems.hex_b2.hex_a7.Thm_NRR_Geometry_widthFunction_neg_body
import Theorems.hex_99.hex_83.Thm_NRR_Halfspace_mem_halfspace
import Theorems.hex_6a.hex_fc.Thm_NRR_Halfspace_of_eq_lowerClosedHalfspace
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp
import Theorems.hex_3e.hex_d9.Thm_NRR_NiceMV_eval_def
import Theorems.hex_54.hex_83.Thm_NRR_NiceMV_ext
import Theorems.hex_c5.hex_5f.Thm_NRR_NiceMV_ofFunction_eval
import Theorems.hex_c8.hex_bf.Thm_NRR_NiceMV_reflect_eval
import Theorems.hex_21.hex_e7.Thm_NRR_NiceMV_zero_iff
import Theorems.hex_9a.hex_ba.Thm_NRR_PowerDiagram_areaVec_apply
import Theorems.hex_97.hex_2a.Thm_NRR_PowerDiagram_bodyCellBody_carrier
import Theorems.hex_6e.hex_8b.Thm_NRR_PowerDiagram_bodyCellSet_def
import Theorems.hex_c0.hex_1d.Thm_NRR_PowerDiagram_mem_cell
import Theorems.hex_ad.hex_2e.Thm_NRR_PrimeConfigurationModel_reference_smul
import Theorems.hex_d2.hex_02.Thm_NRR_PrimeConfigurationModel_toConfig_smul
import Theorems.hex_85.hex_32.Thm_NRR_PrimeSymmetry_smulParamProd_apply
import Theorems.hex_a0.hex_10.Thm_NRR_PrimeSymmetry_smulParamProd_one
import Theorems.hex_8c.hex_55.Thm_NRR_PrimeSymmetry_toPerm_apply
import Theorems.hex_41.hex_77.Thm_NRR_SignedInterval_coe_center
import Theorems.hex_e5.hex_e3.Thm_NRR_SignedInterval_coe_left
import Theorems.hex_f3.hex_f6.Thm_NRR_SignedInterval_coe_right
import Theorems.hex_df.hex_2d.Thm_NRR_SignedInterval_coord_center
import Theorems.hex_69.hex_a7.Thm_NRR_SignedInterval_coord_left
import Theorems.hex_a0.hex_d8.Thm_NRR_SignedInterval_coord_right
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
import Theorems.hex_df.hex_f3.Thm_NRR_TopBottomComplement_toSeparator_carrier
import Theorems.hex_f1.hex_7d.Thm_NRR_TopBottomComplement_toSeparator_lower
import Theorems.hex_27.hex_7e.Thm_NRR_TopBottomComplement_toSeparator_upper
import Theorems.hex_b2.hex_00.Thm_NRR_TopBottomSeparator_signedDistanceMap_apply
import Theorems.hex_ef.hex_93.Thm_NRR_TopBottomSeparator_toNiceMV_eval
import Theorems.hex_f8.hex_23.Thm_NRR_ZeroSum_continuous_relabel
import Theorems.hex_03.hex_01.Thm_NRR_ZeroSum_smul_def
import Theorems.hex_8f.hex_2b.Thm_NRR_coordinateDeviation_prime_smul
import Theorems.hex_1c.hex_0a.Thm_NRR_perimeterNiceMV_eval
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
import Theorems.hex_71.hex_47.Thm_SphereOddDegree_GradedCupPullback_pow_succ
import Theorems.hex_27.hex_e0.Thm_SphereOddDegree_GradedCupPullback_pow_zero
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_0b.hex_3e.Thm_SphereOddDegree_SphereDegreeSetup_degreeTopCat_id
import Theorems.hex_b4.hex_42.Thm_SphereOddDegree_SphereDegreeSetup_degree_id
import Theorems.hex_62.hex_66.Thm_SphereOddDegree_SphereOrientationPos_degree_id
import Theorems.hex_13.hex_82.Thm_SphereOddDegree_SphereOrientation_degreeTop_id
import Theorems.hex_af.hex_20.Thm_SphereOddDegree_SphereOrientation_degree_id
import Theorems.hex_4e.hex_9e.Thm_SphereOddDegree_SphereSuspensionTower_degreeSetup_orientation
import Theorems.hex_47.hex_47.Thm_SphereOddDegree_SphereSuspensionTower_isoSucc_zero
import Theorems.hex_ff.hex_2a.Thm_SphereOddDegree_SphereSuspensionTower_orientation_iso
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_37.hex_62.Thm_SphereOddDegree_aug_generator
import Theorems.hex_77.hex_72.Thm_SphereOddDegree_classifyingHomAb_of
import Theorems.hex_82.hex_ae.Thm_SphereOddDegree_cochainCast_cast
import Theorems.hex_f5.hex_60.Thm_SphereOddDegree_cochainCast_zero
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
import Theorems.hex_d0.hex_96.Thm_SphereOddDegree_cupPowZMod2_succ
import Theorems.hex_4c.hex_9e.Thm_SphereOddDegree_cupPowZMod2_zero
import Theorems.hex_89.hex_e4.Thm_SphereOddDegree_degreeMonoidHomTop_apply
import Theorems.hex_4e.hex_fa.Thm_SphereOddDegree_degreeOfIsoTop_id
import Theorems.hex_fa.hex_1d.Thm_SphereOddDegree_degreeOfIso_id
import Theorems.hex_e8.hex_6a.Thm_SphereOddDegree_degreePos_id
import Theorems.hex_b7.hex_8b.Thm_SphereOddDegree_degreeRingEquivOfIso_apply
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_e0.hex_3b.Thm_SphereOddDegree_inducedOnRPFiberEquiv_apply
import Theorems.hex_90.hex_41.Thm_SphereOddDegree_inducedOnRPFiberMap_coe
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_31.hex_f3.Thm_SphereOddDegree_modelAlpha_pow_succ_eq_zero
import Theorems.hex_a6.hex_97.Thm_SphereOddDegree_modelAlpha_zero_eq_zero
import Theorems.hex_d1.hex_02.Thm_SphereOddDegree_modelTopClass_one
import Theorems.hex_fc.hex_ad.Thm_SphereOddDegree_modelTopClass_zero
import Theorems.hex_8e.hex_23.Thm_SphereOddDegree_projLiftPath_zero
import Theorems.hex_00.hex_b2.Thm_SphereOddDegree_projMonodromyEquiv_apply
import Theorems.hex_c3.hex_48.Thm_SphereOddDegree_projMonodromyHom_apply
import Theorems.hex_bd.hex_f6.Thm_SphereOddDegree_projMonodromy_symm_apply_left
import Theorems.hex_ff.hex_39.Thm_SphereOddDegree_projMonodromy_symm_apply_right
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_63.hex_72.Thm_SphereOddDegree_rpTopPullback_antipodal
import Theorems.hex_84.hex_da.Thm_SphereOddDegree_rpTopPullback_id
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
import Theorems.hex_5c.hex_d6.Thm_SphereOddDegree_smallChainsInclusion_f_apply
import Theorems.hex_d7.hex_e7.Thm_SphereOddDegree_sphereTopHomologyIso_of_pos_eq
import Theorems.hex_47.hex_03.Thm_SphereOddDegree_sphereTopHomologyIso_unconditional_eq
import Theorems.hex_9e.hex_55.Thm_SphereOddDegree_subChainToSmall_f_apply
import Theorems.hex_c1.hex_af.Thm_SphereOddDegree_toTopCatSphereMap_apply
import Theorems.hex_aa.hex_91.Thm_SphereOddDegree_toTopCatSphereMap_id
import Theorems.hex_6c.hex_5a.Thm_SphereOddDegree_topCatSphereHomeomorph_apply
import Theorems.hex_a2.hex_16.Thm_SphereOddDegree_topCatSphereHomeomorph_symm_apply
import Theorems.hex_94.hex_48.Thm_SphereOddDegree_topCatSphereIso_hom_apply
import Theorems.hex_c0.hex_dd.Thm_SphereOddDegree_topCatSphereIso_inv_apply
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.EMP.NormalizedWeightSpace.ext
attribute [local ext] NRR.EMP.VariableBody.WeightBox.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local ext] NRR.NiceMV.ext
attribute [local ext] SphereOddDegree.RP.hom_ext
attribute [local simp] NRR.BarredPermutation.blockCount_relabel
attribute [local simp] NRR.BarredPermutation.blockIndex_relabel
attribute [local simp] NRR.BarredPermutation.canonicalConfig_pts
attribute [local simp] NRR.BarredPermutation.dualDimension_relabel
attribute [local simp] NRR.BarredPermutation.isTop_relabel
attribute [local simp] NRR.BarredPermutation.isVertex_relabel
attribute [local simp] NRR.BarredPermutation.orientationSign_ne_zero
attribute [local simp] NRR.BarredPermutation.orientationSign_sq
attribute [local simp] NRR.BarredPermutation.orientationTransport_sq
attribute [local simp] NRR.BarredPermutation.prime_smul_def
attribute [local simp] NRR.BarredPermutation.sameBlock_relabel
attribute [local simp] NRR.BodySpace.full_body_area
attribute [local simp] NRR.BodySpace.full_body_carrier
attribute [local simp] NRR.BodySpace.parentAt_body_area
attribute [local simp] NRR.BodySpace.parentAt_body_carrier
attribute [local simp] NRR.BodySpace.toGeometryConvexBody_area
attribute [local simp] NRR.BodySpace.toGeometryConvexBody_carrier
attribute [local simp] NRR.Config.smul_def
attribute [local simp] NRR.ConvexSubbody.body_carrier
attribute [local simp] NRR.ConvexSubbody.coe_to_set
attribute [local simp] NRR.ConvexSubbody.toNonemptyCompacts_carrier
attribute [local simp] NRR.ConvexSubbody.widthFunction_def
attribute [local simp] NRR.EMP.NormalizedWeightSpace.coe_zero
attribute [local simp] NRR.EMP.VariableBody.WeightBox.valContinuous_apply
attribute [local simp] NRR.EMP.VariableBody.areaVec_apply
attribute [local simp] NRR.EMP.VariableBody.canonicalCell_carrier
attribute [local simp] NRR.EMP.VariableBody.cellArea_def
attribute [local simp] NRR.EMP.VariableBody.cellSet_def
attribute [local simp] NRR.EMP.VariableBody.child_body
attribute [local simp] NRR.EMP.VariableBody.normalizedWeightBox_coe
attribute [local simp] NRR.EMP.VariableBody.solidBody_area
attribute [local simp] NRR.EMP.VariableBody.solidBody_carrier
attribute [local simp] NRR.EMP.addConstWeight_apply
attribute [local simp] NRR.EMP.areaDeviation_apply
attribute [local simp] NRR.EMP.areaVec_apply
attribute [local simp] NRR.EMP.augmentedAreaDeviation_apply
attribute [local simp] NRR.EMP.equalAreaTarget_apply
attribute [local simp] NRR.EMP.normalizeWeight_apply
attribute [local simp] NRR.EMP.normalizedAreaDeviation_coe
attribute [local simp] NRR.EMP.powerPartitionPerimeterVec_apply
attribute [local simp] NRR.EMP.powerPartitionPiece_carrier
attribute [local simp] NRR.EMP.weightSum_zero
attribute [local simp] NRR.FoxNeuwirthOrderComplex.FaceMap.comp_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.FaceMap.id_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Realization.vertex_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Realization.vertex_apply_of_ne
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Realization.vertex_self
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Simplex.restrict_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Simplex.restrict_comp
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Simplex.restrict_id
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_interHalfspace
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.cutLowerClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.cutUpperClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutLowerClosed
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutUpperClosed
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearIsometryEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_neg
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.neg_carrier
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_neg_body
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.toMathlib_carrier
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_scalePos_body
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec
attribute [local simp] NRR.Geometry.planarPerimeter_neg
attribute [local simp] NRR.Geometry.planarPerimeter_scalePos
attribute [local simp] NRR.Geometry.planarPerimeter_translate
attribute [local simp] NRR.Geometry.widthFunction_neg_body
attribute [local simp] NRR.Halfspace.mem_halfspace
attribute [local simp] NRR.Halfspace.of_eq_lowerClosedHalfspace
attribute [local simp] NRR.NiceMV.eval_def
attribute [local simp] NRR.NiceMV.ofFunction_eval
attribute [local simp] NRR.NiceMV.reflect_eval
attribute [local simp] NRR.NiceMV.zero_iff
attribute [local simp] NRR.PowerDiagram.areaVec_apply
attribute [local simp] NRR.PowerDiagram.bodyCellBody_carrier
attribute [local simp] NRR.PowerDiagram.bodyCellSet_def
attribute [local simp] NRR.PowerDiagram.mem_cell
attribute [local simp] NRR.PrimeConfigurationModel.reference_smul
attribute [local simp] NRR.PrimeConfigurationModel.toConfig_smul
attribute [local simp] NRR.PrimeSymmetry.smulParamProd_apply
attribute [local simp] NRR.PrimeSymmetry.smulParamProd_one
attribute [local simp] NRR.PrimeSymmetry.toPerm_apply
attribute [local simp] NRR.SignedInterval.coe_center
attribute [local simp] NRR.SignedInterval.coe_left
attribute [local simp] NRR.SignedInterval.coe_right
attribute [local simp] NRR.SignedInterval.coord_center
attribute [local simp] NRR.SignedInterval.coord_left
attribute [local simp] NRR.SignedInterval.coord_right
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody
attribute [local simp] NRR.TopBottomComplement.toSeparator_carrier
attribute [local simp] NRR.TopBottomComplement.toSeparator_lower
attribute [local simp] NRR.TopBottomComplement.toSeparator_upper
attribute [local simp] NRR.TopBottomSeparator.signedDistanceMap_apply
attribute [local simp] NRR.TopBottomSeparator.toNiceMV_eval
attribute [local simp] NRR.ZeroSum.smul_def
attribute [local simp] NRR.perimeterNiceMV_eval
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
attribute [local simp] SphereOddDegree.GradedCupPullback.pow_succ
attribute [local simp] SphereOddDegree.GradedCupPullback.pow_zero
attribute [local simp] SphereOddDegree.SphereDegreeSetup.degreeTopCat_id
attribute [local simp] SphereOddDegree.SphereDegreeSetup.degree_id
attribute [local simp] SphereOddDegree.SphereOrientation.degreeTop_id
attribute [local simp] SphereOddDegree.SphereOrientation.degree_id
attribute [local simp] SphereOddDegree.SphereOrientationPos.degree_id
attribute [local simp] SphereOddDegree.SphereSuspensionTower.degreeSetup_orientation
attribute [local simp] SphereOddDegree.SphereSuspensionTower.isoSucc_zero
attribute [local simp] SphereOddDegree.SphereSuspensionTower.orientation_iso
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.aug_generator
attribute [local simp] SphereOddDegree.classifyingHomAb_of
attribute [local simp] SphereOddDegree.cochainCast_cast
attribute [local simp] SphereOddDegree.cochainCast_zero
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
attribute [local simp] SphereOddDegree.cupPowZMod2_succ
attribute [local simp] SphereOddDegree.cupPowZMod2_zero
attribute [local simp] SphereOddDegree.degreeMonoidHomTop_apply
attribute [local simp] SphereOddDegree.degreeOfIsoTop_id
attribute [local simp] SphereOddDegree.degreeOfIso_id
attribute [local simp] SphereOddDegree.degreePos_id
attribute [local simp] SphereOddDegree.degreeRingEquivOfIso_apply
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.inducedOnRPFiberEquiv_apply
attribute [local simp] SphereOddDegree.inducedOnRPFiberMap_coe
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber
attribute [local simp] SphereOddDegree.modelAlpha_pow_succ_eq_zero
attribute [local simp] SphereOddDegree.modelAlpha_zero_eq_zero
attribute [local simp] SphereOddDegree.modelTopClass_one
attribute [local simp] SphereOddDegree.modelTopClass_zero
attribute [local simp] SphereOddDegree.projLiftPath_zero
attribute [local simp] SphereOddDegree.projMonodromyEquiv_apply
attribute [local simp] SphereOddDegree.projMonodromyHom_apply
attribute [local simp] SphereOddDegree.projMonodromy_symm_apply_left
attribute [local simp] SphereOddDegree.projMonodromy_symm_apply_right
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local simp] SphereOddDegree.proj_apply
attribute [local simp] SphereOddDegree.rpTopPullback_antipodal
attribute [local simp] SphereOddDegree.rpTopPullback_id
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id
attribute [local simp] SphereOddDegree.smallChainsInclusion_f_apply
attribute [local simp] SphereOddDegree.sphereTopHomologyIso_of_pos_eq
attribute [local simp] SphereOddDegree.sphereTopHomologyIso_unconditional_eq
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
namespace NRR
open scoped BigOperators
variable {p : Nat}
namespace FoxNeuwirthOrderComplex
def relabelEquiv (sigma : Equiv.Perm (Fin p)) :
    BarredPermutation p ≃ BarredPermutation p where
  toFun c := c.relabel sigma
  invFun c := c.relabel sigma.symm
  left_inv c := by
    calc
      (c.relabel sigma).relabel sigma.symm = c.relabel (sigma.symm * sigma) :=
        (BarredPermutation.relabel_mul sigma.symm sigma c).symm
      _ = c.relabel 1 := by
        congr 1
        apply Equiv.ext
        intro i
        exact sigma.symm_apply_apply i
      _ = c := BarredPermutation.relabel_one c
  right_inv c := by
    calc
      (c.relabel sigma.symm).relabel sigma = c.relabel (sigma * sigma.symm) :=
        (BarredPermutation.relabel_mul sigma sigma.symm c).symm
      _ = c.relabel 1 := by
        congr 1
        apply Equiv.ext
        intro i
        exact sigma.apply_symm_apply i
      _ = c := BarredPermutation.relabel_one c
@[simp] theorem relabelEquiv_apply
    (sigma : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    relabelEquiv sigma c = c.relabel sigma :=
  rfl
@[simp] theorem relabel_symm_relabel
    (sigma : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    (c.relabel sigma).relabel sigma.symm = c := by
  exact (relabelEquiv sigma).left_inv c
@[simp] theorem relabel_relabel_symm
    (sigma : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    (c.relabel sigma.symm).relabel sigma = c := by
  exact (relabelEquiv sigma).right_inv c
def PairCompatible (a b : BarredPermutation p) : Prop :=
  a = b ∨ ProperFace a b ∨ ProperFace b a
noncomputable instance pairCompatibleDecidable (a b : BarredPermutation p) :
    Decidable (PairCompatible a b) :=
  Classical.propDecidable _
def pairConstraint (a b : BarredPermutation p) :
    Set (BarredPermutation p → Real) :=
  {weight | PairCompatible a b ∨ weight a = 0 ∨ weight b = 0}
theorem isClosed_pairConstraint (a b : BarredPermutation p) :
    IsClosed (pairConstraint a b) := by
  by_cases h : PairCompatible a b
  · simpa [pairConstraint, h]
  · have ha : IsClosed {weight : BarredPermutation p → Real | weight a = 0} :=
      isClosed_eq (continuous_apply a) continuous_const
    have hb : IsClosed {weight : BarredPermutation p → Real | weight b = 0} :=
      isClosed_eq (continuous_apply b) continuous_const
    have heq : pairConstraint a b =
        {weight : BarredPermutation p → Real | weight a = 0} ∪
          {weight : BarredPermutation p → Real | weight b = 0} := by
      ext weight
      simp [pairConstraint, h]
    rw [heq]
    exact ha.union hb
theorem chainSupported_set_eq :
    {weight : BarredPermutation p → Real | ChainSupported weight} =
      ⋂ a, ⋂ b, pairConstraint a b := by
  ext weight
  constructor
  · intro h
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro a b
    change PairCompatible a b ∨ weight a = 0 ∨ weight b = 0
    by_cases ha : weight a = 0
    · exact Or.inr (Or.inl ha)
    by_cases hb : weight b = 0
    · exact Or.inr (Or.inr hb)
    by_cases hab : a = b
    · exact Or.inl (Or.inl hab)
    rcases h ha hb hab with hface | hface
    · exact Or.inl (Or.inr (Or.inl hface))
    · exact Or.inl (Or.inr (Or.inr hface))
  · intro h a b ha hb hab
    have hp := Set.mem_iInter.mp (Set.mem_iInter.mp h a) b
    change PairCompatible a b ∨ weight a = 0 ∨ weight b = 0 at hp
    rcases hp with hcompat | hzeroa | hzerob
    · rcases hcompat with hab' | hface | hface
      · exact (hab hab').elim
      · exact Or.inl hface
      · exact Or.inr hface
    · exact (ha hzeroa).elim
    · exact (hb hzerob).elim
theorem isClosed_chainSupported :
    IsClosed {weight : BarredPermutation p → Real | ChainSupported weight} := by
  rw [chainSupported_set_eq]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_pairConstraint a b
theorem realization_carrier_eq :
    {weight : BarredPermutation p → Real |
        (∀ c, 0 ≤ weight c) ∧
        (∑ c, weight c = 1) ∧
        ChainSupported weight} =
      stdSimplex Real (BarredPermutation p) ∩
        {weight | ChainSupported weight} := by
  ext weight
  change
    ((∀ c, 0 ≤ weight c) ∧ (∑ c, weight c = 1) ∧ ChainSupported weight) ↔
      (((∀ c, 0 ≤ weight c) ∧ (∑ c, weight c = 1)) ∧ ChainSupported weight)
  tauto
theorem isCompact_realizationCarrier :
    IsCompact {weight : BarredPermutation p → Real |
      (∀ c, 0 ≤ weight c) ∧
      (∑ c, weight c = 1) ∧
      ChainSupported weight} := by
  rw [realization_carrier_eq]
  have hsimplex : IsCompact (stdSimplex Real (BarredPermutation p)) :=
    isCompact_stdSimplex ℝ (BarredPermutation p)
  exact hsimplex.inter_right isClosed_chainSupported
namespace Realization
noncomputable instance instMetricSpace : MetricSpace (Realization p) :=
  MetricSpace.induced Subtype.val Subtype.val_injective inferInstance
instance instNonempty : Nonempty (Realization p) :=
  ⟨vertex ⟨1, ∅⟩⟩
noncomputable instance instCompactSpace : CompactSpace (Realization p) :=
  isCompact_iff_compactSpace.mp isCompact_realizationCarrier
def relabel (sigma : Equiv.Perm (Fin p)) (x : Realization p) : Realization p :=
  ⟨fun c => x (c.relabel sigma.symm), by
    refine ⟨?_, ?_, ?_⟩
    · intro c
      exact x.nonneg (c.relabel sigma.symm)
    · calc
        (∑ c : BarredPermutation p, x (c.relabel sigma.symm)) = ∑ c, x c := by
          simpa using (relabelEquiv sigma.symm).sum_comp (fun c => x c)
        _ = 1 := x.sum_eq_one
    · intro a b ha hb hab
      have hcomp := x.chainSupported ha hb (by
        intro h
        apply hab
        simpa using congrArg (fun c => c.relabel sigma) h)
      rcases hcomp with hface | hface
      · exact Or.inl <| by
          have := (properFace_relabel_iff sigma
            (a.relabel sigma.symm) (b.relabel sigma.symm)).2 hface
          simpa using this
      · exact Or.inr <| by
          have := (properFace_relabel_iff sigma
            (b.relabel sigma.symm) (a.relabel sigma.symm)).2 hface
          simpa using this⟩
@[simp] theorem relabel_apply
    (sigma : Equiv.Perm (Fin p)) (x : Realization p)
    (c : BarredPermutation p) :
    relabel sigma x c = x (c.relabel sigma.symm) :=
  rfl
@[simp] theorem relabel_one (x : Realization p) :
    relabel 1 x = x := by
  ext c
  change x (c.relabel (1 : Equiv.Perm (Fin p)).symm) = x c
  rw [show (1 : Equiv.Perm (Fin p)).symm = 1 by
    apply Equiv.ext
    intro i
    exact (1 : Equiv.Perm (Fin p)).symm_apply_apply i]
  rw [BarredPermutation.relabel_one]
theorem relabel_mul
    (sigma tau : Equiv.Perm (Fin p)) (x : Realization p) :
    relabel (sigma * tau) x = relabel sigma (relabel tau x) := by
  ext c
  simp only [relabel_apply]
  exact congrArg x (BarredPermutation.relabel_mul tau.symm sigma.symm c)
instance primeSymmetryAction (hp : Nat.Prime p) :
    MulAction (PrimeSymmetry hp) (Realization p) where
  smul g x := relabel (PrimeSymmetry.toPerm hp g) x
  one_smul x := relabel_one x
  mul_smul g h x := by
    exact relabel_mul (PrimeSymmetry.toPerm hp g)
      (PrimeSymmetry.toPerm hp h) x
@[simp] theorem prime_smul_apply
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (x : Realization p) (c : BarredPermutation p) :
    (g • x) c = x (c.relabel (PrimeSymmetry.toPerm hp g).symm) :=
  rfl
theorem continuous_relabel (sigma : Equiv.Perm (Fin p)) :
    Continuous fun x : Realization p => relabel sigma x := by
  rw [continuous_induced_rng]
  exact continuous_pi fun c =>
    (continuous_apply (c.relabel sigma.symm)).comp continuous_subtype_val
theorem support_nonempty (x : Realization p) :
    x.support.Nonempty := by
  by_contra h
  have hzero : ∀ c, x c = 0 := by
    intro c
    by_contra hc
    exact h ⟨c, (mem_support_iff x c).2 hc⟩
  have : (∑ c, x c) = 0 := by simp [hzero]
  linarith [x.sum_eq_one]
theorem exists_minimal_support_cell (x : Realization p) :
    ∃ c, c ∈ x.support ∧
      ∀ d, d ∈ x.support → c.IsFace d := by
  classical
  obtain ⟨c, hc, hmin⟩ :=
    Finset.exists_min_image x.support BarredPermutation.dualDimension
      x.support_nonempty
  refine ⟨c, hc, ?_⟩
  intro d hd
  by_cases hcd : c = d
  · simpa [hcd] using BarredPermutation.isFace_refl c
  have hc0 : x c ≠ 0 := (mem_support_iff x c).1 hc
  have hd0 : x d ≠ 0 := (mem_support_iff x d).1 hd
  rcases x.chainSupported hc0 hd0 hcd with hface | hface
  · exact hface.1
  · have hle := hmin d hd
    exact (not_lt_of_ge hle hface.2).elim
noncomputable def xCoord (x : Realization p) (i : Fin p) : Real :=
  ∑ c, x c * (c.blockIndex i : Real)
noncomputable def yCoord (x : Realization p) (i : Fin p) : Real :=
  ∑ c, x c * ((c.rank i).1 : Real)
noncomputable def site (x : Realization p) (i : Fin p) : E2 :=
  !₂[x.xCoord i, x.yCoord i]
@[simp] theorem site_x (x : Realization p) (i : Fin p) :
    x.site i 0 = x.xCoord i := by
  simp [site]
@[simp] theorem site_y (x : Realization p) (i : Fin p) :
    x.site i 1 = x.yCoord i := by
  simp [site]
theorem xCoord_lt_of_minimal_block_lt
    (x : Realization p) (c : BarredPermutation p)
    (hc : c ∈ x.support)
    (hface : ∀ d, d ∈ x.support → c.IsFace d)
    {i j : Fin p} (hij : c.blockIndex i < c.blockIndex j) :
    x.xCoord i < x.xCoord j := by
  classical
  unfold xCoord
  apply Finset.sum_lt_sum
  · intro d hd
    by_cases hxd : x d = 0
    · simp [hxd]
    · have hds : d ∈ x.support := (mem_support_iff x d).2 hxd
      have hle := (hface d hds).1 i j (Nat.le_of_lt hij)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (x.nonneg d)
  · refine ⟨c, Finset.mem_univ c, ?_⟩
    have hxc0 : x c ≠ 0 := (mem_support_iff x c).1 hc
    have hxc : 0 < x c := lt_of_le_of_ne (x.nonneg c) (Ne.symm hxc0)
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hij) hxc
theorem yCoord_lt_of_minimal_rank_lt
    (x : Realization p) (c : BarredPermutation p)
    (hc : c ∈ x.support)
    (hface : ∀ d, d ∈ x.support → c.IsFace d)
    {i j : Fin p} (hblock : c.SameBlock i j)
    (hij : (c.rank i).1 < (c.rank j).1) :
    x.yCoord i < x.yCoord j := by
  classical
  unfold yCoord
  apply Finset.sum_lt_sum
  · intro d hd
    by_cases hxd : x d = 0
    · simp [hxd]
    · have hds : d ∈ x.support := (mem_support_iff x d).2 hxd
      have hlt := ((hface d hds).2.1 i j hblock).1 hij
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast (Nat.le_of_lt hlt)) (x.nonneg d)
  · refine ⟨c, Finset.mem_univ c, ?_⟩
    have hxc0 : x c ≠ 0 := (mem_support_iff x c).1 hc
    have hxc : 0 < x c := lt_of_le_of_ne (x.nonneg c) (Ne.symm hxc0)
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hij) hxc
theorem site_injective (x : Realization p) :
    Function.Injective x.site := by
  classical
  intro i j hsite
  by_contra hij
  obtain ⟨c, hc, hface⟩ := x.exists_minimal_support_cell
  rcases lt_trichotomy (c.blockIndex i) (c.blockIndex j) with hlt | heq | hgt
  · have hs : x.xCoord i < x.xCoord j :=
      x.xCoord_lt_of_minimal_block_lt c hc hface hlt
    have he : x.xCoord i = x.xCoord j := by
      simpa [site] using congrArg (fun q : E2 => q 0) hsite
    exact (ne_of_lt hs) he
  · have hblock : c.SameBlock i j := heq
    have hrank : c.rank i ≠ c.rank j := by
      intro hrank
      exact hij (c.rank.injective hrank)
    rcases lt_or_gt_of_ne hrank with hlt | hgt
    · have hs : x.yCoord i < x.yCoord j :=
        x.yCoord_lt_of_minimal_rank_lt c hc hface hblock hlt
      have he : x.yCoord i = x.yCoord j := by
        simpa [site] using congrArg (fun q : E2 => q 1) hsite
      exact (ne_of_lt hs) he
    · have hblock' : c.SameBlock j i := hblock.symm
      have hs : x.yCoord j < x.yCoord i :=
        x.yCoord_lt_of_minimal_rank_lt c hc hface hblock' hgt
      have he : x.yCoord j = x.yCoord i := by
        simpa [site] using congrArg (fun q : E2 => q 1) hsite.symm
      exact (ne_of_lt hs) he
  · have hs : x.xCoord j < x.xCoord i :=
      x.xCoord_lt_of_minimal_block_lt c hc hface hgt
    have he : x.xCoord j = x.xCoord i := by
      simpa [site] using congrArg (fun q : E2 => q 0) hsite.symm
    exact (ne_of_lt hs) he
noncomputable def toConfig (x : Realization p) : Config p :=
  ⟨x.site, x.site_injective⟩
@[simp] theorem toConfig_pts (x : Realization p) (i : Fin p) :
    x.toConfig.pts i = x.site i :=
  rfl
theorem continuous_xCoord (i : Fin p) :
    Continuous fun x : Realization p => x.xCoord i := by
  unfold xCoord
  exact continuous_finsetSum _ fun c _ =>
    ((continuous_apply c).comp continuous_subtype_val).mul continuous_const
theorem continuous_yCoord (i : Fin p) :
    Continuous fun x : Realization p => x.yCoord i := by
  unfold yCoord
  exact continuous_finsetSum _ fun c _ =>
    ((continuous_apply c).comp continuous_subtype_val).mul continuous_const
theorem continuous_site :
    Continuous fun x : Realization p => x.site := by
  exact continuous_pi fun i => by
    change Continuous fun x : Realization p =>
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm !₂[x.xCoord i, x.yCoord i]
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp
    rw [continuous_pi_iff]
    intro j
    fin_cases j
    · exact continuous_xCoord (p := p) i
    · exact continuous_yCoord (p := p) i
theorem continuous_toConfig :
    Continuous (toConfig : Realization p → Config p) := by
  rw [continuous_induced_rng]
  exact continuous_site
theorem xCoord_relabel
    (sigma : Equiv.Perm (Fin p)) (x : Realization p) (i : Fin p) :
    (relabel sigma x).xCoord i = x.xCoord (sigma.symm i) := by
  classical
  unfold xCoord
  simpa [relabel_apply] using
    (relabelEquiv sigma.symm).sum_comp
      (fun c => x c * (c.blockIndex (sigma.symm i) : Real))
theorem yCoord_relabel
    (sigma : Equiv.Perm (Fin p)) (x : Realization p) (i : Fin p) :
    (relabel sigma x).yCoord i = x.yCoord (sigma.symm i) := by
  classical
  unfold yCoord
  simpa [relabel_apply] using
    (relabelEquiv sigma.symm).sum_comp
      (fun c => x c * ((c.rank (sigma.symm i)).1 : Real))
theorem site_relabel
    (sigma : Equiv.Perm (Fin p)) (x : Realization p) (i : Fin p) :
    (relabel sigma x).site i = x.site (sigma.symm i) := by
  ext j
  fin_cases j
  · simp [site, xCoord_relabel]
  · simp [site, yCoord_relabel]
theorem toConfig_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) (x : Realization p) :
    (g • x).toConfig = g • x.toConfig := by
  apply Subtype.ext
  funext i
  exact site_relabel (PrimeSymmetry.toPerm hp g) x i
theorem continuous_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) :
    Continuous fun x : Realization p => g • x :=
  continuous_relabel (PrimeSymmetry.toPerm hp g)
noncomputable def reference (hp : Nat.Prime p) (x : Realization p) : ZeroSum p :=
  coordinateDeviation hp.pos (fun i => x.xCoord i)
theorem continuous_reference (hp : Nat.Prime p) :
    Continuous (reference hp : Realization p → ZeroSum p) := by
  exact (coordinateDeviation hp.pos).continuous_of_finiteDimensional.comp
    (continuous_pi fun i => continuous_xCoord (p := p) i)
theorem reference_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) (x : Realization p) :
    reference hp (g • x) = g • reference hp x := by
  unfold reference
  have hcoords :
      (fun i => (g • x).xCoord i) = g • (fun i => x.xCoord i) := by
    funext i
    exact xCoord_relabel (PrimeSymmetry.toPerm hp g) x i
  rw [hcoords]
  exact coordinateDeviation_prime_smul hp (fun i => x.xCoord i) g
end Realization
noncomputable def orderComplexModel (hp : Nat.Prime p) :
    PrimeConfigurationModel hp := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact
    { Point := Realization p
      continuous_smul := Realization.continuous_smul hp
      toConfig := ⟨Realization.toConfig, Realization.continuous_toConfig⟩
      toConfig_equivariant := by
        intro g x
        exact Realization.toConfig_smul hp g x
      reference := ⟨Realization.reference hp, Realization.continuous_reference hp⟩
      reference_equivariant := by
        intro g x
        exact Realization.reference_smul hp g x }
end FoxNeuwirthOrderComplex
end NRR


