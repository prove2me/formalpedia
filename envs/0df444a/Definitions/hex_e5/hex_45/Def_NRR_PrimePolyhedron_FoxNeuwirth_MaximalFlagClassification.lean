-- Prove2me | Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:54:21.933639+00:00
-- url     : https://prove2.me/theorems/e545b58a-5906-572a-a5d1-eb0042fde492
-- title:
--   Maximal Flag Classification
-- statement:
--   Definitions and structural lemmas for Maximal Flag Classification, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagClassification.lean

import Definitions.hex_66.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepOne
import Theorems.hex_b0.hex_a7.Thm_NRR_BarredPermutation_TopCell_smul_coe
import Theorems.hex_57.hex_84.Thm_NRR_BarredPermutation_bars_card_le
import Theorems.hex_b7.hex_a3.Thm_NRR_BarredPermutation_blockCount_relabel
import Theorems.hex_c8.hex_94.Thm_NRR_BarredPermutation_blockIndex_relabel
import Theorems.hex_9a.hex_c4.Thm_NRR_BarredPermutation_canonicalConfig_pts
import Theorems.hex_49.hex_30.Thm_NRR_BarredPermutation_dualDimension_eq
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
import Theorems.hex_fa.hex_47.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_toSimplex_apply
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
attribute [local simp] NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.toSimplex_apply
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
namespace NRR
variable {p : Nat}
namespace BarredPermutation
def rankPrefix (c : BarredPermutation p) (r : Fin (p - 1)) : Finset (Fin p) :=
  Finset.univ.filter fun x => (c.rank x).1 ≤ r.1
theorem mem_rankPrefix {c : BarredPermutation p} {r : Fin (p - 1)} {x : Fin p} :
    x ∈ rankPrefix c r ↔ (c.rank x).1 ≤ r.1 := by
  simp only [rankPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
def barLeft (r : Fin (p - 1)) : Fin p :=
  ⟨r.1, by have := r.2; omega⟩
def barRight (r : Fin (p - 1)) : Fin p :=
  ⟨r.1 + 1, by have := r.2; omega⟩
@[simp] theorem barLeft_val (r : Fin (p - 1)) : (barLeft r).1 = r.1 := rfl
@[simp] theorem barRight_val (r : Fin (p - 1)) : (barRight r).1 = r.1 + 1 := rfl
theorem card_rankPrefix (c : BarredPermutation p) (r : Fin (p - 1)) :
    (rankPrefix c r).card = r.1 + 1 := by
  classical
  let e : {x : Fin p // x ∈ rankPrefix c r} ≃ Fin (r.1 + 1) :=
    { toFun := fun x => ⟨(c.rank x.1).1, by
        have hx : (c.rank x.1).1 ≤ r.1 := mem_rankPrefix.mp x.2
        omega⟩
      invFun := fun q =>
        ⟨c.rank.symm ⟨q.1, by have := r.2; have := q.2; omega⟩, by
          simp only [mem_rankPrefix, Equiv.apply_symm_apply]
          omega⟩
      left_inv := fun x => by
        apply Subtype.ext
        simp
      right_inv := fun q => by
        apply Fin.ext
        simp }
  simpa using Fintype.card_congr e
theorem blockIndex_mono_rank
    (c : BarredPermutation p) {x y : Fin p}
    (hxy : (c.rank x).1 ≤ (c.rank y).1) :
    c.blockIndex x ≤ c.blockIndex y := by
  unfold blockIndex
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, lt_of_lt_of_le hr.2 hxy⟩
theorem blockIndex_lt_of_rank_le_bar_lt
    (c : BarredPermutation p) (r : Fin (p - 1)) (hr : r ∈ c.bars)
    {x y : Fin p} (hx : (c.rank x).1 ≤ r.1)
    (hy : r.1 < (c.rank y).1) :
    c.blockIndex x < c.blockIndex y := by
  unfold blockIndex
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, by omega⟩
  · intro hEq
    have hrRight : r ∈ c.bars.filter (fun q => q.1 < (c.rank y).1) := by
      simp [hr, hy]
    have hrLeft : r ∉ c.bars.filter (fun q => q.1 < (c.rank x).1) := by
      simp [hr, not_lt_of_ge hx]
    rw [hEq] at hrLeft
    exact hrLeft hrRight
theorem mem_bars_iff_adjacent_blockIndex_lt
    (c : BarredPermutation p) (r : Fin (p - 1)) :
    r ∈ c.bars ↔
      c.blockIndex (c.rank.symm (barLeft r)) <
        c.blockIndex (c.rank.symm (barRight r)) := by
  constructor
  · intro hr
    apply blockIndex_lt_of_rank_le_bar_lt c r hr
    · simp
    · simp
  · intro hlt
    by_contra hr
    unfold blockIndex at hlt
    have heq :
        c.bars.filter (fun q => q.1 < (c.rank (c.rank.symm (barLeft r))).1) =
        c.bars.filter (fun q => q.1 < (c.rank (c.rank.symm (barRight r))).1) := by
      ext q
      by_cases hqr : q = r
      · subst q
        simp [hr]
      · simp
        omega
    simp only [Equiv.apply_symm_apply] at heq hlt
    rw [heq] at hlt
    exact (Nat.lt_irrefl _ hlt)
theorem rank_lt_of_mem_prefix_of_not_mem_prefix
    {a b : BarredPermutation p} (hface : a.IsFace b)
    (r : Fin (p - 1)) (hr : r ∈ b.bars)
    {x y : Fin p} (hx : x ∈ rankPrefix b r)
    (hy : y ∉ rankPrefix b r) :
    (a.rank x).1 < (a.rank y).1 := by
  have hxb : (b.rank x).1 ≤ r.1 := by simpa [rankPrefix] using hx
  have hyb : r.1 < (b.rank y).1 := by
    simpa [rankPrefix] using hy
  have hblock : b.blockIndex x < b.blockIndex y :=
    blockIndex_lt_of_rank_le_bar_lt b r hr hxb hyb
  by_contra hxy
  have hyx : (a.rank y).1 < (a.rank x).1 := by
    have hne : x ≠ y := by
      intro h
      subst y
      exact hy hx
    have hrankne : a.rank x ≠ a.rank y := fun h => hne (a.rank.injective h)
    omega
  have hale : a.blockIndex y ≤ a.blockIndex x :=
    blockIndex_mono_rank a (Nat.le_of_lt hyx)
  have hble : b.blockIndex y ≤ b.blockIndex x := hface.1 y x hale
  omega
theorem rankPrefix_eq_of_isFace
    {a b : BarredPermutation p} (hface : a.IsFace b)
    (r : Fin (p - 1)) (hr : r ∈ b.bars) :
    rankPrefix a r = rankPrefix b r := by
  classical
  let A := rankPrefix a r
  let B := rankPrefix b r
  have hcard : A.card = B.card := by
    simp [A, B, card_rankPrefix]
  apply Finset.eq_of_subset_of_card_le
  · intro x hxA
    by_contra hxB
    have hnotBA : ¬ B ⊆ A := by
      intro hBA
      have hEq : B = A := Finset.eq_of_subset_of_card_le hBA (by omega)
      exact hxB (by simpa [A, B, hEq] using hxA)
    obtain ⟨y, hyB, hyA⟩ := Finset.not_subset.mp hnotBA
    have hyx := rank_lt_of_mem_prefix_of_not_mem_prefix hface r hr hyB hxB
    have hxrank : (a.rank x).1 ≤ r.1 := mem_rankPrefix.mp hxA
    have hyrank : r.1 < (a.rank y).1 := by
      by_contra hcon
      exact hyA (mem_rankPrefix.mpr (by omega))
    omega
  · simp [card_rankPrefix]
theorem bars_subset_of_isFace
    {a b : BarredPermutation p} (hface : a.IsFace b) :
    b.bars ⊆ a.bars := by
  intro r hr
  let x : Fin p := a.rank.symm (barLeft r)
  let y : Fin p := a.rank.symm (barRight r)
  have hprefix := rankPrefix_eq_of_isFace hface r hr
  have hxB : x ∈ rankPrefix b r := by
    rw [← hprefix]
    simp [rankPrefix, x]
  have hyB : y ∉ rankPrefix b r := by
    rw [← hprefix]
    simp [rankPrefix, y]
  have hxb : (b.rank x).1 ≤ r.1 := by simpa [rankPrefix] using hxB
  have hyb : r.1 < (b.rank y).1 := by simpa [rankPrefix] using hyB
  have hbxy : b.blockIndex x < b.blockIndex y :=
    blockIndex_lt_of_rank_le_bar_lt b r hr hxb hyb
  have haxy_le : a.blockIndex x ≤ a.blockIndex y := by
    apply blockIndex_mono_rank
    simp [x, y]
  have haxy_ne : a.blockIndex x ≠ a.blockIndex y := by
    intro heq
    have h1 := hface.1 x y (Nat.le_of_eq heq)
    have h2 := hface.1 y x (Nat.le_of_eq heq.symm)
    omega
  apply (mem_bars_iff_adjacent_blockIndex_lt a r).2
  simpa [x, y] using lt_of_le_of_ne haxy_le haxy_ne
theorem blockIndex_eq_barCount_before_vertexRank
    {a b : BarredPermutation p} (hface : a.IsFace b)
    (x : Fin p) :
    b.blockIndex x =
      (b.bars.filter fun r => r.1 < (a.rank x).1).card := by
  unfold blockIndex
  congr 1
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, hlt⟩
    refine ⟨hr, ?_⟩
    have hprefix := rankPrefix_eq_of_isFace hface r hr
    by_contra hnot
    have hxa : x ∈ rankPrefix a r := mem_rankPrefix.mpr (by omega)
    have hxb : x ∈ rankPrefix b r := by rw [← hprefix]; exact hxa
    have hle := mem_rankPrefix.mp hxb
    omega
  · rintro ⟨hr, hlt⟩
    refine ⟨hr, ?_⟩
    have hprefix := rankPrefix_eq_of_isFace hface r hr
    by_contra hnot
    have hxb : x ∈ rankPrefix b r := mem_rankPrefix.mpr (by omega)
    have hxa : x ∈ rankPrefix a r := by rw [hprefix]; exact hxb
    have hle := mem_rankPrefix.mp hxa
    omega
end BarredPermutation
namespace FoxNeuwirthOrderComplex
namespace Simplex
noncomputable def maximalDimensionOrderIso
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) : Fin p ≃o Fin p := by
  classical
  have hbound : ∀ i : Fin p,
      (s (Fin.cast (FoxNeuwirthChain.maximalIndex_eq hp).symm i)).dualDimension < p := by
    intro i
    have hle := TopFlagSubdivision.dualDimension_le_top hp.pos
      (s (Fin.cast (FoxNeuwirthChain.maximalIndex_eq hp).symm i))
    have := hp.pos; omega
  set f : Fin p → Fin p := fun i =>
    ⟨(s (Fin.cast (FoxNeuwirthChain.maximalIndex_eq hp).symm i)).dualDimension, hbound i⟩
    with hf
  have hmono : StrictMono f := by
    intro i j hlt
    have hpf := s.properFace
      (show (Fin.cast (FoxNeuwirthChain.maximalIndex_eq hp).symm i)
          < (Fin.cast (FoxNeuwirthChain.maximalIndex_eq hp).symm j) by
        rw [Fin.lt_def]; simpa using hlt)
    exact Fin.lt_def.mpr hpf.2
  exact
    { toEquiv := Equiv.ofBijective f (by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨hmono.injective, rfl⟩)
      map_rel_iff' := hmono.le_iff_le }
theorem maximal_dualDimension
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) (i : Fin p) :
    (s (Fin.cast (FoxNeuwirthChain.maximalIndex_eq hp).symm i)).dualDimension = i.1 := by
  have h := Fin.coe_orderIso_apply (maximalDimensionOrderIso hp s) i
  exact h
theorem maximal_bars_card
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) (i : Fin p) :
    (s (Fin.cast (FoxNeuwirthChain.maximalIndex_eq hp).symm i)).bars.card =
      p - 1 - i.1 := by
  have hdim := maximal_dualDimension hp s i
  rw [BarredPermutation.dualDimension_eq _ hp.pos] at hdim
  have hle := BarredPermutation.bars_card_le
    (s (Fin.cast (FoxNeuwirthChain.maximalIndex_eq hp).symm i))
  omega
end Simplex
namespace MaximalFlagCode
theorem consecutive_sdiff_card
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) (q : Fin (p - 1)) :
    ((s (simplexIndex hp (stageIndex hp q.castSucc))).bars \
        (s (simplexIndex hp (stageIndex hp q.succ))).bars).card = 1 := by
  have hstep :
      simplexIndex hp (stageIndex hp q.castSucc) <
        simplexIndex hp (stageIndex hp q.succ) := by
    apply Fin.lt_def.mpr
    change q.1 < q.1 + 1
    omega
  have hsub : (s (simplexIndex hp (stageIndex hp q.succ))).bars ⊆
      (s (simplexIndex hp (stageIndex hp q.castSucc))).bars :=
    BarredPermutation.bars_subset_of_isFace (s.properFace hstep).1
  rw [Finset.card_sdiff_of_subset hsub]
  have ha := Simplex.maximal_bars_card hp s (stageIndex hp q.castSucc)
  have hb := Simplex.maximal_bars_card hp s (stageIndex hp q.succ)
  have hqc : (stageIndex hp q.castSucc).1 = q.1 := rfl
  have hqs : (stageIndex hp q.succ).1 = q.1 + 1 := rfl
  have hq2 : q.1 < p - 1 := q.2
  simp only [simplexIndex] at ha hb ⊢
  rw [ha, hb, hqc, hqs]
  omega
noncomputable def removedBarAt
    (hp : Nat.Prime p) (s : Simplex p (p - 1))
    (q : Fin (p - 1)) : Fin (p - 1) :=
  Classical.choose (Finset.card_eq_one.mp (consecutive_sdiff_card hp s q))
theorem removedBarAt_spec
    (hp : Nat.Prime p) (s : Simplex p (p - 1))
    (q : Fin (p - 1)) :
    (s (simplexIndex hp (stageIndex hp q.castSucc))).bars \
        (s (simplexIndex hp (stageIndex hp q.succ))).bars = {removedBarAt hp s q} := by
  exact Classical.choose_spec
    (Finset.card_eq_one.mp (consecutive_sdiff_card hp s q))
theorem maximal_bars_mono
    (hp : Nat.Prime p) (s : Simplex p (p - 1))
    {i j : Fin p} (hij : i ≤ j) :
    (s (simplexIndex hp j)).bars ⊆ (s (simplexIndex hp i)).bars := by
  by_cases hEq : i = j
  · subst j
    exact Finset.Subset.rfl
  · have hij' : i < j := lt_of_le_of_ne hij hEq
    exact BarredPermutation.bars_subset_of_isFace
      (s.properFace (by
        apply Fin.lt_def.mpr
        change i.1 < j.1
        exact Fin.lt_def.mp hij')).1
theorem removedBarAt_injective
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    Function.Injective (removedBarAt hp s) := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (fun h => hne h.symm)
      (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne h.symm))
  have hiMem : removedBarAt hp s i ∈
      (s (simplexIndex hp (stageIndex hp i.castSucc))).bars := by
    have h : removedBarAt hp s i ∈
        (s (simplexIndex hp (stageIndex hp i.castSucc))).bars \
          (s (simplexIndex hp (stageIndex hp i.succ))).bars := by
      rw [removedBarAt_spec hp s i]; simp
    exact (Finset.mem_sdiff.mp h).1
  have hiNot : removedBarAt hp s i ∉
      (s (simplexIndex hp (stageIndex hp i.succ))).bars := by
    have h : removedBarAt hp s i ∈
        (s (simplexIndex hp (stageIndex hp i.castSucc))).bars \
          (s (simplexIndex hp (stageIndex hp i.succ))).bars := by
      rw [removedBarAt_spec hp s i]; simp
    exact (Finset.mem_sdiff.mp h).2
  have hjMem : removedBarAt hp s j ∈
      (s (simplexIndex hp (stageIndex hp j.castSucc))).bars := by
    have h : removedBarAt hp s j ∈
        (s (simplexIndex hp (stageIndex hp j.castSucc))).bars \
          (s (simplexIndex hp (stageIndex hp j.succ))).bars := by
      rw [removedBarAt_spec hp s j]; simp
    exact (Finset.mem_sdiff.mp h).1
  rw [← hij] at hjMem
  have hsub := maximal_bars_mono hp s
    (show stageIndex hp i.succ ≤ stageIndex hp j.castSucc by
      change i.1 + 1 ≤ j.1
      omega)
  exact hiNot (hsub hjMem)
noncomputable def decodedRemoval
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    Equiv.Perm (Fin (p - 1)) :=
  Equiv.ofBijective (removedBarAt hp s) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨removedBarAt_injective hp s, by simp⟩)
@[simp] theorem decodedRemoval_apply
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) (q : Fin (p - 1)) :
    decodedRemoval hp s q = removedBarAt hp s q :=
  rfl
noncomputable def simplexToCode
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) : Code p where
  bottom := (s (simplexIndex hp (firstStage hp))).rank
  removal := decodedRemoval hp s
  top := (s (simplexIndex hp (lastStage hp))).rank
theorem card_removedBefore
    (z : Code p) (j : Fin p) :
    (removedBefore z j).card = j.1 := by
  classical
  let e : {r : Fin (p - 1) // r ∈ removedBefore z j} ≃ Fin j.1 :=
    { toFun := fun r => ⟨(z.removal.symm r.1).1, by
        have h := r.2
        simp only [removedBefore, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h⟩
      invFun := fun q => ⟨z.removal ⟨q.1, lt_of_lt_of_le q.2 (by omega)⟩, by
        simp only [removedBefore, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply]
        exact q.2⟩
      left_inv := fun r => by ext; simp
      right_inv := fun q => by ext; simp }
  simpa using Fintype.card_congr e
theorem card_retainedBars
    (z : Code p) (j : Fin p) :
    (retainedBars z j).card = p - 1 - j.1 := by
  rw [retainedBars, Finset.card_sdiff_of_subset (Finset.subset_univ _), card_removedBefore]
  simp
theorem retainedBars_simplexToCode
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) (j : Fin p) :
    retainedBars (simplexToCode hp s) j =
      (s (simplexIndex hp j)).bars := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    rw [mem_retainedBars_iff] at hr
    let q := (decodedRemoval hp s).symm r
    have hqrem : removedBarAt hp s q = r := by
      rw [← decodedRemoval_apply hp s q]
      exact (decodedRemoval hp s).apply_symm_apply r
    have hqmem : r ∈ (s (simplexIndex hp (stageIndex hp q.castSucc))).bars := by
      rw [← hqrem]
      exact (Finset.mem_sdiff.mp (by
        rw [removedBarAt_spec hp s q]
        simp)).1
    have hsub :
        (s (simplexIndex hp (stageIndex hp q.castSucc))).bars ⊆
          (s (simplexIndex hp j)).bars :=
      maximal_bars_mono hp s (by
        change j.1 ≤ q.1
        simpa [q, simplexToCode] using hr)
    exact hsub hqmem
  · rw [card_retainedBars]
    have h := Simplex.maximal_bars_card hp s j
    simp only [simplexIndex]
    omega
theorem stageBlock_simplexToCode
    (hp : Nat.Prime p) (s : Simplex p (p - 1))
    (j : Fin p) (x : Fin p) :
    stageBlock (simplexToCode hp s) j x =
      (s (simplexIndex hp j)).blockIndex x := by
  have hbars := retainedBars_simplexToCode hp s j
  have hface :
      (s (simplexIndex hp (firstStage hp))).IsFace (s (simplexIndex hp j)) := by
    by_cases hj0 : j = firstStage hp
    · subst j
      exact BarredPermutation.isFace_refl _
    · exact (s.properFace (by
        apply Fin.lt_def.mpr
        have hjval : j.1 ≠ 0 := by
          intro hzero
          apply hj0
          apply Fin.ext
          simpa [firstStage] using hzero
        change 0 < j.1
        omega)).1
  unfold stageBlock
  rw [hbars]
  simp only [simplexToCode]
  exact (BarredPermutation.blockIndex_eq_barCount_before_vertexRank
      hface x).symm
theorem rank_lt_iff_blockIndex_topRank
    (hp : Nat.Prime p) (s : Simplex p (p - 1))
    (j : Fin p) (x y : Fin p) :
    ((s (simplexIndex hp j)).rank x).1 <
        ((s (simplexIndex hp j)).rank y).1 ↔
      (toLex ((s (simplexIndex hp j)).blockIndex x,
          ((s (simplexIndex hp (lastStage hp))).rank x).1) : Nat ×ₗ Nat) <
        toLex ((s (simplexIndex hp j)).blockIndex y,
          ((s (simplexIndex hp (lastStage hp))).rank y).1) := by
  let c := s (simplexIndex hp j)
  let t := s (simplexIndex hp (lastStage hp))
  have hct : c.IsFace t := by
    by_cases hj : j = lastStage hp
    · subst j
      exact BarredPermutation.isFace_refl _
    · exact (s.properFace (by
        apply Fin.lt_def.mpr
        have hjval : j.1 ≠ p - 1 := by
          intro hlast
          apply hj
          apply Fin.ext
          simpa [lastStage] using hlast
        change j.1 < p - 1
        have := j.2
        omega)).1
  rw [Prod.Lex.toLex_lt_toLex]
  constructor
  · intro hxy
    have hle := BarredPermutation.blockIndex_mono_rank c (Nat.le_of_lt hxy)
    by_cases heq : c.blockIndex x = c.blockIndex y
    · have hsame : c.SameBlock x y := heq
      have htop := (hct.2.1 x y hsame).1 hxy
      exact Or.inr ⟨heq, htop⟩
    · exact Or.inl (lt_of_le_of_ne hle heq)
  · intro hkey
    rcases hkey with hblock | ⟨hblock, htop⟩
    · by_contra hnot
      have hyx : (s (simplexIndex hp j)).blockIndex y ≤ (s (simplexIndex hp j)).blockIndex x :=
        BarredPermutation.blockIndex_mono_rank c (Nat.le_of_not_lt hnot)
      omega
    · have hsame : c.SameBlock x y := hblock
      exact (hct.2.1 x y hsame).2 htop
theorem stageCell_simplexToCode
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) (j : Fin p) :
    stageCell (simplexToCode hp s) j = s (simplexIndex hp j) := by
  apply BarredPermutation.ext
  · apply perm_eq_of_lt_iff
    intro x y
    simp only [Fin.lt_def, stageCell]
    rw [stageRank_lt_iff]
    simp only [stageKey, stageBlock_simplexToCode]
    simp only [simplexToCode]
    exact (rank_lt_iff_blockIndex_topRank hp s j x y).symm
  · exact retainedBars_simplexToCode hp s j
@[simp] theorem toSimplex_simplexToCode
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    toSimplex hp (simplexToCode hp s) = s := by
  apply Simplex.ext
  intro i
  rw [toSimplex_apply, stageCell_simplexToCode hp s (stageIndex hp i)]
  rfl
@[simp] theorem simplexToCode_toSimplex
    (hp : Nat.Prime p) (z : Code p) :
    simplexToCode hp (toSimplex hp z) = z := by
  apply toSimplex_injective hp
  exact toSimplex_simplexToCode hp _
noncomputable def maximalFlagEquiv
    (hp : Nat.Prime p) : Code p ≃ Simplex p (p - 1) where
  toFun := toSimplex hp
  invFun := simplexToCode hp
  left_inv := simplexToCode_toSimplex hp
  right_inv := toSimplex_simplexToCode hp
end MaximalFlagCode
end FoxNeuwirthOrderComplex
namespace AAK
end AAK
end NRR


