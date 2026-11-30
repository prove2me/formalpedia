-- Prove2me | Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:46:56.069278+00:00
-- url     : https://prove2.me/theorems/8531e277-c5eb-535f-b5c9-dab5779ca155
-- title:
--   Maximal Flag Bridge
-- statement:
--   Definitions and structural lemmas for Maximal Flag Bridge, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean

import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Theorems.hex_b0.hex_a7.Thm_NRR_BarredPermutation_TopCell_smul_coe
import Theorems.hex_57.hex_84.Thm_NRR_BarredPermutation_bars_card_le
import Theorems.hex_b7.hex_a3.Thm_NRR_BarredPermutation_blockCount_relabel
import Theorems.hex_c8.hex_94.Thm_NRR_BarredPermutation_blockIndex_relabel
import Theorems.hex_9a.hex_c4.Thm_NRR_BarredPermutation_canonicalConfig_pts
import Theorems.hex_49.hex_30.Thm_NRR_BarredPermutation_dualDimension_eq
import Theorems.hex_9b.hex_7d.Thm_NRR_BarredPermutation_dualDimension_relabel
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
import Theorems.hex_6e.hex_ed.Thm_NRR_FoxNeuwirthOrderComplex_FoxNeuwirthChain_topChain_apply
import Theorems.hex_6a.hex_e2.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_apply
import Theorems.hex_4f.hex_17.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_apply_of_ne
import Theorems.hex_b2.hex_cb.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_self
import Theorems.hex_10.hex_aa.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_restrict_apply
import Theorems.hex_4a.hex_0e.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_restrict_comp
import Theorems.hex_f2.hex_05.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_restrict_id
import Theorems.hex_6e.hex_d3.Thm_NRR_FoxNeuwirthOrderComplex_SimplicialChain_relabel_apply
import Theorems.hex_65.hex_17.Thm_NRR_FoxNeuwirthOrderComplex_SimplicialChain_relabel_one
import Theorems.hex_67.hex_da.Thm_NRR_FoxNeuwirthOrderComplex_SimplicialChain_single_apply_of_ne
import Theorems.hex_5b.hex_d7.Thm_NRR_FoxNeuwirthOrderComplex_SimplicialChain_single_self
import Theorems.hex_46.hex_25.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_barIndicator_of_mem
import Theorems.hex_e0.hex_22.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_barIndicator_of_not_mem
import Theorems.hex_99.hex_62.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_chain_apply
import Theorems.hex_a5.hex_0e.Thm_NRR_FoxNeuwirth_card_shuffleIndex
import Theorems.hex_f8.hex_6c.Thm_NRR_FoxNeuwirth_cellularBoundary_apply
import Theorems.hex_76.hex_e0.Thm_NRR_FoxNeuwirth_mem_faces_iff
import Theorems.hex_a0.hex_dd.Thm_NRR_FoxNeuwirth_mem_facets_iff
import Theorems.hex_b0.hex_1b.Thm_NRR_FoxNeuwirth_primeTopIncidenceData_boundary
import Theorems.hex_8b.hex_21.Thm_NRR_FoxNeuwirth_shuffleMultiplicity_self
import Theorems.hex_26.hex_f0.Thm_NRR_FoxNeuwirth_shuffleMultiplicity_zero
import Theorems.hex_fb.hex_84.Thm_NRR_FoxNeuwirth_signedIncidence_of_facet
import Theorems.hex_52.hex_c4.Thm_NRR_FoxNeuwirth_signedIncidence_of_not_facet
import Theorems.hex_4b.hex_a5.Thm_NRR_FoxNeuwirth_topIncidenceBoundary_orientedTopChain_apply
import Theorems.hex_c5.hex_3f.Thm_NRR_FoxNeuwirth_uniformWeights_apply
import Theorems.hex_16.hex_63.Thm_NRR_FoxNeuwirth_unsignedIncidence_of_facet
import Theorems.hex_d2.hex_eb.Thm_NRR_FoxNeuwirth_unsignedIncidence_of_not_facet
import Theorems.hex_a7.hex_cb.Thm_NRR_FoxNeuwirth_zeroFacetBoundary_apply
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
import Theorems.hex_c3.hex_35.Thm_NRR_PrimeConfigurationModel_scaledReference_apply
import Theorems.hex_39.hex_7e.Thm_NRR_PrimeConfigurationModel_sites_apply
import Theorems.hex_ae.hex_76.Thm_NRR_PrimeConfigurationModel_smulBodyPointInterval_one
import Theorems.hex_48.hex_a5.Thm_NRR_PrimeConfigurationModel_smulBodyPoint_one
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
import Theorems.hex_03.hex_01.Thm_NRR_ZeroSum_smul_def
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
attribute [local simp] NRR.BarredPermutation.TopCell.smul_coe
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
attribute [local simp] NRR.FoxNeuwirth.card_shuffleIndex
attribute [local simp] NRR.FoxNeuwirth.cellularBoundary_apply
attribute [local simp] NRR.FoxNeuwirth.mem_faces_iff
attribute [local simp] NRR.FoxNeuwirth.mem_facets_iff
attribute [local simp] NRR.FoxNeuwirth.primeTopIncidenceData_boundary
attribute [local simp] NRR.FoxNeuwirth.shuffleMultiplicity_self
attribute [local simp] NRR.FoxNeuwirth.shuffleMultiplicity_zero
attribute [local simp] NRR.FoxNeuwirth.signedIncidence_of_facet
attribute [local simp] NRR.FoxNeuwirth.signedIncidence_of_not_facet
attribute [local simp] NRR.FoxNeuwirth.topIncidenceBoundary_orientedTopChain_apply
attribute [local simp] NRR.FoxNeuwirth.uniformWeights_apply
attribute [local simp] NRR.FoxNeuwirth.unsignedIncidence_of_facet
attribute [local simp] NRR.FoxNeuwirth.unsignedIncidence_of_not_facet
attribute [local simp] NRR.FoxNeuwirth.zeroFacetBoundary_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.FaceMap.comp_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.FaceMap.id_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.topChain_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Realization.vertex_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Realization.vertex_apply_of_ne
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Realization.vertex_self
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Simplex.restrict_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Simplex.restrict_comp
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Simplex.restrict_id
attribute [local simp] NRR.FoxNeuwirthOrderComplex.SimplicialChain.relabel_apply
attribute [local simp] NRR.FoxNeuwirthOrderComplex.SimplicialChain.relabel_one
attribute [local simp] NRR.FoxNeuwirthOrderComplex.SimplicialChain.single_apply_of_ne
attribute [local simp] NRR.FoxNeuwirthOrderComplex.SimplicialChain.single_self
attribute [local simp] NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.barIndicator_of_mem
attribute [local simp] NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.barIndicator_of_not_mem
attribute [local simp] NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.chain_apply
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
attribute [local simp] NRR.PrimeConfigurationModel.scaledReference_apply
attribute [local simp] NRR.PrimeConfigurationModel.sites_apply
attribute [local simp] NRR.PrimeConfigurationModel.smulBodyPointInterval_one
attribute [local simp] NRR.PrimeConfigurationModel.smulBodyPoint_one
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
namespace MaximalFlagCode
def removedBefore (z : Code p) (j : Fin p) : Finset (Fin (p - 1)) :=
  Finset.univ.filter fun r => (z.removal.symm r).1 < j.1
def retainedBars (z : Code p) (j : Fin p) : Finset (Fin (p - 1)) :=
  Finset.univ \ removedBefore z j
@[simp] theorem mem_retainedBars_iff
    (z : Code p) (j : Fin p) (r : Fin (p - 1)) :
    r ∈ retainedBars z j ↔ j.1 ≤ (z.removal.symm r).1 := by
  simp [retainedBars, removedBefore]
def stageBlock (z : Code p) (j : Fin p) (x : Fin p) : Nat :=
  ((retainedBars z j).filter fun r => r.1 < (z.bottom x).1).card
def stageKey (z : Code p) (j : Fin p) (x : Fin p) : Nat ×ₗ Nat :=
  toLex (stageBlock z j x, (z.top x).1)
theorem stageKey_injective (z : Code p) (j : Fin p) :
    Function.Injective (stageKey z j) := by
  intro x y h
  apply z.top.injective
  apply Fin.ext
  exact congrArg (fun k => (ofLex k).2) h
def ordinalRankNat (key : Fin p → Nat ×ₗ Nat) (x : Fin p) : Nat :=
  (Finset.univ.filter fun y => key y < key x).card
theorem ordinalRankNat_lt (key : Fin p → Nat ×ₗ Nat) (x : Fin p) :
    ordinalRankNat key x < p := by
  have hssub :
      (Finset.univ.filter fun y : Fin p => key y < key x) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro hEq
    have hx : x ∈ (Finset.univ.filter fun y : Fin p => key y < key x) := by
      rw [hEq]
      simp
    simpa using hx
  simpa [ordinalRankNat] using Finset.card_lt_card hssub
def ordinalRankFin (key : Fin p → Nat ×ₗ Nat) (x : Fin p) : Fin p :=
  ⟨ordinalRankNat key x, ordinalRankNat_lt key x⟩
theorem ordinalRankFin_lt_of_lt
    {key : Fin p → Nat ×ₗ Nat} {x y : Fin p}
    (hxy : key x < key y) :
    ordinalRankFin key x < ordinalRankFin key y := by
  have hssub :
      (Finset.univ.filter fun z : Fin p => key z < key x) ⊂
        (Finset.univ.filter fun z : Fin p => key z < key y) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact lt_trans hz hxy
    · intro hEq
      have hxRight : x ∈ (Finset.univ.filter fun z : Fin p => key z < key y) := by
        simp [hxy]
      have hxLeft : x ∉ (Finset.univ.filter fun z : Fin p => key z < key x) := by
        simp
      rw [← hEq] at hxRight
      exact hxLeft hxRight
  exact Finset.card_lt_card hssub
theorem ordinalRankFin_injective
    {key : Fin p → Nat ×ₗ Nat} (hkey : Function.Injective key) :
    Function.Injective (ordinalRankFin key) := by
  intro x y hxy
  by_contra hne
  have hkeyne : key x ≠ key y := by
    intro h
    exact hne (hkey h)
  rcases lt_or_gt_of_ne hkeyne with hlt | hgt
  · exact (Fin.ne_of_lt (ordinalRankFin_lt_of_lt hlt)) hxy
  · exact (Fin.ne_of_lt (ordinalRankFin_lt_of_lt hgt)) hxy.symm
noncomputable def stageRank (z : Code p) (j : Fin p) : Equiv.Perm (Fin p) :=
  Equiv.ofBijective (ordinalRankFin (stageKey z j)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨ordinalRankFin_injective (stageKey_injective z j), by simp⟩)
@[simp] theorem stageRank_apply (z : Code p) (j : Fin p) (x : Fin p) :
    (stageRank z j x).1 = ordinalRankNat (stageKey z j) x :=
  rfl
theorem stageRank_lt_iff
    (z : Code p) (j : Fin p) (x y : Fin p) :
    (stageRank z j x).1 < (stageRank z j y).1 ↔
      stageKey z j x < stageKey z j y := by
  constructor
  · intro hrank
    rcases lt_trichotomy (stageKey z j x) (stageKey z j y) with hxy | hEq | hyx
    · exact hxy
    · have hlabel : x = y := stageKey_injective z j hEq
      subst y
      exact (Nat.lt_irrefl _ hrank).elim
    · have hrev : (stageRank z j y).1 < (stageRank z j x).1 :=
        ordinalRankFin_lt_of_lt hyx
      omega
  · intro h
    exact ordinalRankFin_lt_of_lt h
def bottomPrefix (z : Code p) (r : Fin (p - 1)) : Finset (Fin p) :=
  Finset.univ.filter fun x => (z.bottom x).1 ≤ r.1
theorem card_bottomPrefix (z : Code p) (r : Fin (p - 1)) :
    (bottomPrefix z r).card = r.1 + 1 := by
  classical
  have hbij : (bottomPrefix z r).card
      = (Finset.univ.filter (fun y : Fin p => y.1 ≤ r.1)).card := by
    apply Finset.card_nbij' (i := z.bottom) (j := z.bottom.symm)
    · intro x hx
      simp only [bottomPrefix, Finset.coe_filter, Set.mem_ofPred_eq,
        Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro y hy
      simp only [bottomPrefix, Finset.coe_filter, Set.mem_ofPred_eq,
        Finset.mem_univ, true_and] at hy ⊢
      simpa using hy
    · intro x hx; simp
    · intro y hy; simp
  rw [hbij]
  have hset : (Finset.univ.filter (fun y : Fin p => y.1 ≤ r.1))
       = Finset.Iic (⟨r.1, by omega⟩ : Fin p) := by
    ext y; simp [Finset.mem_Iic, Fin.le_def]
  rw [hset, Fin.card_Iic]
theorem stageBlock_lt_of_bottom_le_cut_lt
    (z : Code p) (j : Fin p) (r : Fin (p - 1))
    (hr : r ∈ retainedBars z j) (x y : Fin p)
    (hx : (z.bottom x).1 ≤ r.1) (hy : r.1 < (z.bottom y).1) :
    stageBlock z j x < stageBlock z j y := by
  unfold stageBlock
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, lt_trans hq.2 (lt_of_le_of_lt hx hy)⟩
  · intro hEq
    have hrRight : r ∈ (retainedBars z j).filter
        (fun q => q.1 < (z.bottom y).1) := by
      simp [hr, hy]
    have hrLeft : r ∉ (retainedBars z j).filter
        (fun q => q.1 < (z.bottom x).1) := by
      simp [hr, not_lt_of_ge hx]
    rw [← hEq] at hrRight
    exact hrLeft hrRight
theorem retainedCut_lt_stageRank_iff
    (z : Code p) (j : Fin p) (r : Fin (p - 1))
    (hr : r ∈ retainedBars z j) (x : Fin p) :
    r.1 < (stageRank z j x).1 ↔ r.1 < (z.bottom x).1 := by
  constructor
  · intro hrank
    by_contra hbottom
    have hx : (z.bottom x).1 ≤ r.1 := Nat.le_of_not_gt hbottom
    let lower := Finset.univ.filter fun y : Fin p => stageKey z j y < stageKey z j x
    have hsub : lower ⊂ bottomPrefix z r := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro y hy
        simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [bottomPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hyr
        have hsep := stageBlock_lt_of_bottom_le_cut_lt z j r hr x y hx
          (Nat.lt_of_not_ge hyr)
        have hnot : ¬ stageKey z j y < stageKey z j x := by
          unfold stageKey
          rw [Prod.Lex.toLex_lt_toLex]
          omega
        exact hnot hy
      · intro hEq
        have hxPrefix : x ∈ bottomPrefix z r := by simp [bottomPrefix, hx]
        have hxLower : x ∉ lower := by simp [lower]
        rw [← hEq] at hxPrefix
        exact hxLower hxPrefix
    have hcard := Finset.card_lt_card hsub
    rw [card_bottomPrefix z r] at hcard
    simp only [stageRank_apply, ordinalRankNat] at hrank
    change lower.card < r.1 + 1 at hcard
    change r.1 < lower.card at hrank
    omega
  · intro hbottom
    let lower := Finset.univ.filter fun y : Fin p => stageKey z j y < stageKey z j x
    have hsub : bottomPrefix z r ⊆ lower := by
      intro y hy
      simp only [bottomPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and]
      have hblock := stageBlock_lt_of_bottom_le_cut_lt z j r hr y x hy hbottom
      show stageKey z j y < stageKey z j x
      unfold stageKey
      exact Prod.Lex.left _ _ hblock
    have hcard := Finset.card_le_card hsub
    rw [card_bottomPrefix z r] at hcard
    simp only [stageRank_apply, ordinalRankNat]
    change r.1 + 1 ≤ lower.card at hcard
    change r.1 < lower.card
    omega
noncomputable def stageCell (z : Code p) (j : Fin p) : BarredPermutation p where
  rank := stageRank z j
  bars := retainedBars z j
theorem stageCell_blockIndex
    (z : Code p) (j : Fin p) (x : Fin p) :
    (stageCell z j).blockIndex x = stageBlock z j x := by
  classical
  unfold BarredPermutation.blockIndex stageCell stageBlock
  congr 1
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, hlt⟩
    exact ⟨hr, (retainedCut_lt_stageRank_iff z j r hr x).1 hlt⟩
  · rintro ⟨hr, hlt⟩
    exact ⟨hr, (retainedCut_lt_stageRank_iff z j r hr x).2 hlt⟩
theorem retainedBars_mono
    (z : Code p) {i j : Fin p} (hij : i ≤ j) :
    retainedBars z j ⊆ retainedBars z i := by
  intro r hr
  rw [mem_retainedBars_iff] at hr ⊢
  exact le_trans hij hr
theorem stageBlock_mono
    (z : Code p) (j : Fin p) {x y : Fin p}
    (hxy : (z.bottom x).1 ≤ (z.bottom y).1) :
    stageBlock z j x ≤ stageBlock z j y := by
  unfold stageBlock
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, lt_of_lt_of_le hr.2 hxy⟩
theorem stageBlock_eq_of_le_of_eq
    (z : Code p) {i j : Fin p} (hij : i ≤ j) {x y : Fin p}
    (hxy : stageBlock z i x = stageBlock z i y) :
    stageBlock z j x = stageBlock z j y := by
  classical
  wlog hpos : (z.bottom x).1 ≤ (z.bottom y).1 generalizing x y
  · exact (this hxy.symm (Nat.le_of_not_ge hpos)).symm
  have hset :
      (retainedBars z i).filter (fun r => r.1 < (z.bottom x).1) =
      (retainedBars z i).filter (fun r => r.1 < (z.bottom y).1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, lt_of_lt_of_le hr.2 hpos⟩
    · simpa [stageBlock] using Nat.le_of_eq hxy.symm
  unfold stageBlock
  congr 1
  ext r
  constructor
  · intro hr
    simp only [Finset.mem_filter] at hr ⊢
    refine ⟨hr.1, ?_⟩
    have hri : r ∈ retainedBars z i := retainedBars_mono z hij hr.1
    have hmem : r ∈ (retainedBars z i).filter
        (fun q => q.1 < (z.bottom x).1) := Finset.mem_filter.mpr ⟨hri, hr.2⟩
    rw [hset] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro hr
    simp only [Finset.mem_filter] at hr ⊢
    refine ⟨hr.1, ?_⟩
    have hri : r ∈ retainedBars z i := retainedBars_mono z hij hr.1
    have hmem : r ∈ (retainedBars z i).filter
        (fun q => q.1 < (z.bottom y).1) := Finset.mem_filter.mpr ⟨hri, hr.2⟩
    rw [← hset] at hmem
    exact (Finset.mem_filter.mp hmem).2
theorem stageBlock_order_preserved
    (z : Code p) {i j : Fin p} (hij : i ≤ j) {x y : Fin p}
    (hxy : stageBlock z i x ≤ stageBlock z i y) :
    stageBlock z j x ≤ stageBlock z j y := by
  by_cases hpos : (z.bottom x).1 ≤ (z.bottom y).1
  · exact stageBlock_mono z j hpos
  · have hrev := stageBlock_mono z i (Nat.le_of_not_ge hpos)
    have heq : stageBlock z i x = stageBlock z i y := Nat.le_antisymm hxy hrev
    exact Nat.le_of_eq (stageBlock_eq_of_le_of_eq z hij heq)
theorem retainedBars_ssubset
    (z : Code p) {i j : Fin p} (hij : i < j) :
    retainedBars z j ⊂ retainedBars z i := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨retainedBars_mono z (Nat.le_of_lt hij), ?_⟩
  intro hEq
  have hiBound : i.1 < p - 1 := by omega
  let step : Fin (p - 1) := ⟨i.1, hiBound⟩
  let r : Fin (p - 1) := z.removal step
  have hri : r ∈ retainedBars z i := by
    rw [mem_retainedBars_iff]
    simp [r, step]
  have hrj : r ∉ retainedBars z j := by
    rw [mem_retainedBars_iff]
    simp [r, step]
    omega
  rw [hEq] at hrj
  exact hrj hri
theorem stageCell_properFace
    (hp : Nat.Prime p) (z : Code p) {i j : Fin p} (hij : i < j) :
    ProperFace (stageCell z i) (stageCell z j) := by
  have hle : i ≤ j := Nat.le_of_lt hij
  have hdim : (stageCell z i).dualDimension < (stageCell z j).dualDimension := by
    rw [BarredPermutation.dualDimension_eq _ hp.pos,
      BarredPermutation.dualDimension_eq _ hp.pos]
    have hcard := Finset.card_lt_card (retainedBars_ssubset z hij)
    have hiCard : (retainedBars z i).card ≤ p - 1 := by
      simpa [stageCell] using BarredPermutation.bars_card_le (stageCell z i)
    have hjCard : (retainedBars z j).card ≤ p - 1 := by
      simpa [stageCell] using BarredPermutation.bars_card_le (stageCell z j)
    simp only [stageCell]
    omega
  refine ⟨?_, hdim⟩
  refine ⟨?_, ?_, Nat.le_of_lt hdim⟩
  · intro x y hxy
    rw [stageCell_blockIndex, stageCell_blockIndex] at hxy ⊢
    exact stageBlock_order_preserved z hle hxy
  · intro x y hsame
    rw [BarredPermutation.SameBlock, stageCell_blockIndex,
      stageCell_blockIndex] at hsame
    have hlater := stageBlock_eq_of_le_of_eq z hle hsame
    simp only [stageCell]
    rw [stageRank_lt_iff, stageRank_lt_iff]
    unfold stageKey
    rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    omega
def stageIndex (hp : Nat.Prime p) (i : Fin (p - 1 + 1)) : Fin p :=
  FoxNeuwirthChain.maximalIndexCast hp i
noncomputable def toSimplex (hp : Nat.Prime p) (z : Code p) : Simplex p (p - 1) :=
  ⟨fun i => stageCell z (stageIndex hp i), by
    intro i j hij
    apply stageCell_properFace hp z
    change i.1 < j.1
    exact hij⟩
end MaximalFlagCode
end FoxNeuwirthOrderComplex
namespace AAK
end AAK
end NRR


