-- Prove2me | Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:37:53.337358+00:00
-- url     : https://prove2.me/theorems/ea97e5b1-ae1b-5c9b-b3c7-ed1c66533396
-- title:
--   Facet Shuffle Equiv
-- statement:
--   Definitions and structural lemmas for Facet Shuffle Equiv, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FacetShuffleEquiv.lean

import Definitions.hex_7a.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_ActualCellularBoundary
import Mathlib.Data.Fintype.Sort
import Theorems.hex_83.hex_9a.Thm_NRR_BarredPermutation_TopCell_dimension
import Theorems.hex_b0.hex_a7.Thm_NRR_BarredPermutation_TopCell_smul_coe
import Theorems.hex_b7.hex_a3.Thm_NRR_BarredPermutation_blockCount_relabel
import Theorems.hex_c8.hex_94.Thm_NRR_BarredPermutation_blockIndex_relabel
import Theorems.hex_9a.hex_c4.Thm_NRR_BarredPermutation_canonicalConfig_pts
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
import Theorems.hex_e1.hex_d0.Thm_NRR_FoxNeuwirth_bars_eq_singleton_facetBar
import Theorems.hex_a5.hex_0e.Thm_NRR_FoxNeuwirth_card_shuffleIndex
import Theorems.hex_f8.hex_6c.Thm_NRR_FoxNeuwirth_cellularBoundary_apply
import Theorems.hex_6f.hex_51.Thm_NRR_FoxNeuwirth_facetShuffleCardinality_of_bijection
import Theorems.hex_76.hex_e0.Thm_NRR_FoxNeuwirth_mem_faces_iff
import Theorems.hex_a0.hex_dd.Thm_NRR_FoxNeuwirth_mem_facets_iff
import Theorems.hex_8b.hex_21.Thm_NRR_FoxNeuwirth_shuffleMultiplicity_self
import Theorems.hex_26.hex_f0.Thm_NRR_FoxNeuwirth_shuffleMultiplicity_zero
import Theorems.hex_fb.hex_84.Thm_NRR_FoxNeuwirth_signedIncidence_of_facet
import Theorems.hex_52.hex_c4.Thm_NRR_FoxNeuwirth_signedIncidence_of_not_facet
import Theorems.hex_c5.hex_3f.Thm_NRR_FoxNeuwirth_uniformWeights_apply
import Theorems.hex_16.hex_63.Thm_NRR_FoxNeuwirth_unsignedIncidence_of_facet
import Theorems.hex_d2.hex_eb.Thm_NRR_FoxNeuwirth_unsignedIncidence_of_not_facet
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
attribute [local simp] NRR.FoxNeuwirth.shuffleMultiplicity_self
attribute [local simp] NRR.FoxNeuwirth.shuffleMultiplicity_zero
attribute [local simp] NRR.FoxNeuwirth.signedIncidence_of_facet
attribute [local simp] NRR.FoxNeuwirth.signedIncidence_of_not_facet
attribute [local simp] NRR.FoxNeuwirth.uniformWeights_apply
attribute [local simp] NRR.FoxNeuwirth.unsignedIncidence_of_facet
attribute [local simp] NRR.FoxNeuwirth.unsignedIncidence_of_not_facet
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
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
namespace NRR
variable {p : Nat}
namespace FoxNeuwirth
noncomputable def facetLabelSumEquiv
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2) :
    Fin p ≃
      (Fin (facetLeftSize hp a ha) ⊕
        Fin (p - facetLeftSize hp a ha)) where
  toFun i :=
    if hi : (a.rank i).1 < facetLeftSize hp a ha then
      Sum.inl ⟨(a.rank i).1, hi⟩
    else
      Sum.inr ⟨(a.rank i).1 - facetLeftSize hp a ha, by
        have hirank := (a.rank i).2
        have hk := facetLeftSize_lt hp a ha
        omega⟩
  invFun x :=
    match x with
    | Sum.inl i =>
        a.rank.symm ⟨i.1, lt_trans i.2 (facetLeftSize_lt hp a ha)⟩
    | Sum.inr i =>
        a.rank.symm ⟨facetLeftSize hp a ha + i.1, by
          have hi := i.2
          omega⟩
  left_inv i := by
    dsimp
    split_ifs with hi
    · simp
    · have hge : facetLeftSize hp a ha ≤ (a.rank i).1 := Nat.le_of_not_gt hi
      simpa [Nat.add_sub_of_le hge]
  right_inv x := by
    rcases x with i | i
    · dsimp
      simp
    · dsimp
      have hnot : ¬ facetLeftSize hp a ha + i.1 < facetLeftSize hp a ha := by omega
      simp [hnot]
theorem shuffle_compl_card
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (s : ShuffleIndex p (facetLeftSize hp a ha)) :
    s.1ᶜ.card = p - facetLeftSize hp a ha := by
  rw [Finset.card_compl]
  simpa [s.2]
noncomputable def shuffleMergeEquiv
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (s : ShuffleIndex p (facetLeftSize hp a ha)) :
    (Fin (facetLeftSize hp a ha) ⊕
      Fin (p - facetLeftSize hp a ha)) ≃ Fin p :=
  finSumEquivOfFinset s.2 (shuffle_compl_card hp a ha s)
noncomputable def shuffleRank
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (s : ShuffleIndex p (facetLeftSize hp a ha)) :
    Equiv.Perm (Fin p) :=
  (facetLabelSumEquiv hp a ha).trans (shuffleMergeEquiv hp a ha s)
theorem shuffleRank_apply_left
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (s : ShuffleIndex p (facetLeftSize hp a ha))
    (i : Fin p) (hi : (a.rank i).1 < facetLeftSize hp a ha) :
    shuffleRank hp a ha s i =
      s.1.orderEmbOfFin s.2 ⟨(a.rank i).1, hi⟩ := by
  simp [shuffleRank, facetLabelSumEquiv, shuffleMergeEquiv, hi,
    finSumEquivOfFinset_inl]
theorem shuffleRank_apply_right
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (s : ShuffleIndex p (facetLeftSize hp a ha))
    (i : Fin p) (hi : ¬ (a.rank i).1 < facetLeftSize hp a ha) :
    shuffleRank hp a ha s i =
      s.1ᶜ.orderEmbOfFin (shuffle_compl_card hp a ha s)
        ⟨(a.rank i).1 - facetLeftSize hp a ha, by
          have hirank := (a.rank i).2
          have hk := facetLeftSize_lt hp a ha
          omega⟩ := by
  simp [shuffleRank, facetLabelSumEquiv, shuffleMergeEquiv, hi,
    finSumEquivOfFinset_inr]
theorem sameBlock_iff_same_side
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2) (i j : Fin p) :
    a.SameBlock i j ↔
      ((a.rank i).1 < facetLeftSize hp a ha ↔
        (a.rank j).1 < facetLeftSize hp a ha) := by
  unfold BarredPermutation.SameBlock BarredPermutation.blockIndex
  rw [bars_eq_singleton_facetBar hp a ha]
  by_cases hi : (facetBar hp a ha).1 < (a.rank i).1
  <;> by_cases hj : (facetBar hp a ha).1 < (a.rank j).1
  <;> simp [hi, hj, facetLeftSize, Finset.filter_singleton,
      apply_ite Finset.card, Finset.card_singleton, Finset.card_empty]
  <;> omega
theorem shuffleRank_preserves_sameBlock_order
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (s : ShuffleIndex p (facetLeftSize hp a ha))
    (i j : Fin p) (hij : a.SameBlock i j) :
    ((a.rank i).1 < (a.rank j).1 ↔
      (shuffleRank hp a ha s i).1 < (shuffleRank hp a ha s j).1) := by
  have hside := (sameBlock_iff_same_side hp a ha i j).1 hij
  by_cases hi : (a.rank i).1 < facetLeftSize hp a ha
  · have hj : (a.rank j).1 < facetLeftSize hp a ha := hside.mp hi
    rw [shuffleRank_apply_left hp a ha s i hi,
      shuffleRank_apply_left hp a ha s j hj]
    simp
  · have hj : ¬ (a.rank j).1 < facetLeftSize hp a ha := by
      intro hj
      exact hi (hside.mpr hj)
    rw [shuffleRank_apply_right hp a ha s i hi,
      shuffleRank_apply_right hp a ha s j hj]
    simp
    omega
theorem shuffleTopCell_isFacet
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (s : ShuffleIndex p (facetLeftSize hp a ha)) :
    a.IsFacet
      ((BarredPermutation.TopCell.ofPerm (shuffleRank hp a ha s) :
        BarredPermutation.TopCell p) : BarredPermutation p) := by
  let c : BarredPermutation.TopCell p :=
    BarredPermutation.TopCell.ofPerm (shuffleRank hp a ha s)
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      change 0 ≤ 0
      exact le_rfl
    · intro i j hij
      simpa [c] using shuffleRank_preserves_sameBlock_order hp a ha s i j hij
    · rw [ha, BarredPermutation.TopCell.dimension hp c]
      omega
  · rw [ha, BarredPermutation.TopCell.dimension hp c]
    have := hp.two_le
    omega
noncomputable def shuffleToTopExtension
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2) :
    ShuffleIndex p (facetLeftSize hp a ha) → TopExtension a :=
  fun s =>
    ⟨BarredPermutation.TopCell.ofPerm (shuffleRank hp a ha s),
      shuffleTopCell_isFacet hp a ha s⟩
theorem firstBlockPositions_shuffleToTopExtension
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (s : ShuffleIndex p (facetLeftSize hp a ha)) :
    firstBlockPositions hp a ha (shuffleToTopExtension hp a ha s).1 = s.1 := by
  unfold firstBlockPositions
  -- The TopCell.rank equals shuffleRank
  simp [shuffleToTopExtension, BarredPermutation.TopCell.ofPerm_rank]
  -- Use shuffleRank_apply_left to rewrite the image
  have himage : Finset.image (fun i : FirstBlockLabel hp a ha =>
      shuffleRank hp a ha s i.1) Finset.univ =
    Finset.image (fun j : Fin (facetLeftSize hp a ha) =>
      s.1.orderEmbOfFin s.2 j) Finset.univ := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨(a.rank i.1).1, i.2⟩, (shuffleRank_apply_left hp a ha s i.1 i.2).symm⟩
    · rintro ⟨j, rfl⟩
      let i := (firstBlockEquivFin hp a ha).symm j
      use i
      rw [shuffleRank_apply_left hp a ha s i.1 i.2]
      change s.1.orderEmbOfFin s.2 ((firstBlockEquivFin hp a ha) i) = _
      rw [(firstBlockEquivFin hp a ha).apply_symm_apply j]
  have hcard : Fintype.card (Fin (facetLeftSize hp a ha)) = s.1.card := by
    simpa using s.2.symm
  have hfinal : Finset.image (fun j : Fin (facetLeftSize hp a ha) =>
      s.1.orderEmbOfFin s.2 j) Finset.univ = s.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨j, rfl⟩ := hx
      exact s.1.orderEmbOfFin_mem s.2 j
    · simp [Finset.card_image_of_injective _ (s.1.orderEmbOfFin s.2).injective, hcard]
  exact himage.trans hfinal
@[simp] theorem topExtensionToShuffle_shuffleToTopExtension
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (s : ShuffleIndex p (facetLeftSize hp a ha)) :
    topExtensionToShuffle hp a ha (shuffleToTopExtension hp a ha s) = s := by
  apply Subtype.ext
  exact firstBlockPositions_shuffleToTopExtension hp a ha s
theorem topExtension_preserves_sameBlock_order
    (a : BarredPermutation p) (c : TopExtension a)
    (i j : Fin p) (hij : a.SameBlock i j) :
    ((a.rank i).1 < (a.rank j).1 ↔
      (((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i).1 <
        (((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank j).1) :=
  c.2.1.2.1 i j hij
theorem rank_mem_firstBlockPositions_iff
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (c : TopExtension a) (i : Fin p) :
    ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i ∈
        firstBlockPositions hp a ha c.1 ↔
      (a.rank i).1 < facetLeftSize hp a ha := by
  classical
  rw [firstBlockPositions, Finset.mem_image]
  constructor
  · rintro ⟨j, -, hji⟩
    have hlabels : j.1 = i :=
      (((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank.injective hji)
    simpa [hlabels] using j.2
  · intro hi
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
noncomputable def topExtensionLeftOrderEmb
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (c : TopExtension a) :
    Fin (facetLeftSize hp a ha) ↪o Fin p where
  toFun r :=
    ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank
      (a.rank.symm ⟨r.1, lt_trans r.2 (facetLeftSize_lt hp a ha)⟩)
  inj' := by
    intro r s hrs
    have heq := (((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank.injective hrs)
    have := congr_arg a.rank heq
    simp at this
    exact Fin.ext this
  map_rel_iff' := by
    intro r₁ r₂
    simp only [Fin.le_def]
    let i₁ := a.rank.symm ⟨r₁.1, lt_trans r₁.2 (facetLeftSize_lt hp a ha)⟩
    let i₂ := a.rank.symm ⟨r₂.1, lt_trans r₂.2 (facetLeftSize_lt hp a ha)⟩
    have hi₁ : (a.rank i₁).1 = r₁.1 := by simp [i₁]
    have hi₂ : (a.rank i₂).1 = r₂.1 := by simp [i₂]
    have hs : a.SameBlock i₁ i₂ := by
      rw [sameBlock_iff_same_side hp a ha]
      simp [hi₁, hi₂]
    have hpso := topExtension_preserves_sameBlock_order a c i₁ i₂ hs
    simp only [hi₁, hi₂] at hpso
    show ((c.1 : BarredPermutation p).rank i₁).1 ≤ ((c.1 : BarredPermutation p).rank i₂).1 ↔ r₁.1 ≤ r₂.1
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hpso]
    have heq : ((c.1 : BarredPermutation p).rank i₁).1 = ((c.1 : BarredPermutation p).rank i₂).1 ↔ r₁.1 = r₂.1 := by
      have injc : Function.Injective ((c.1 : BarredPermutation p).rank) := ((c.1 : BarredPermutation p).rank).injective
      constructor
      · intro h
        have heq1 : (c.1 : BarredPermutation p).rank i₁ = (c.1 : BarredPermutation p).rank i₂ := Fin.ext h
        have heq2 : i₁ = i₂ := injc heq1
        rw [← hi₁, ← hi₂, heq2]
      · intro h
        have heq1 : r₁ = r₂ := Fin.ext h
        have heq2 : i₁ = i₂ := congrArg (fun r => a.rank.symm ⟨r.1, lt_trans r.2 (facetLeftSize_lt hp a ha)⟩) heq1
        simp [heq2]
    rw [heq]
theorem topExtensionLeftOrderEmb_mem
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (c : TopExtension a) (r : Fin (facetLeftSize hp a ha)) :
    topExtensionLeftOrderEmb hp a ha c r ∈ firstBlockPositions hp a ha c.1 := by
  apply (rank_mem_firstBlockPositions_iff hp a ha c _).2
  simp [topExtensionLeftOrderEmb]
theorem topExtension_left_rank_eq_orderEmb
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (c : TopExtension a) (i : Fin p)
    (hi : (a.rank i).1 < facetLeftSize hp a ha) :
    ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i =
      (firstBlockPositions hp a ha c.1).orderEmbOfFin
        (card_firstBlockPositions hp a ha c.1)
        ⟨(a.rank i).1, hi⟩ := by
  have hemb :
      topExtensionLeftOrderEmb hp a ha c =
        (firstBlockPositions hp a ha c.1).orderEmbOfFin
          (card_firstBlockPositions hp a ha c.1) :=
    Finset.orderEmbOfFin_unique'
      (card_firstBlockPositions hp a ha c.1)
      (topExtensionLeftOrderEmb_mem hp a ha c)
  have happ := congrArg (fun e => e ⟨(a.rank i).1, hi⟩) hemb
  have hlabel :
      a.rank.symm ⟨(a.rank i).1, lt_trans hi (facetLeftSize_lt hp a ha)⟩ = i := by
    apply a.rank.injective
    apply Fin.ext
    simp
  change ((c.1 : BarredPermutation p).rank
      (a.rank.symm ⟨(a.rank i).1, lt_trans hi (facetLeftSize_lt hp a ha)⟩)) = _ at happ
  rw [hlabel] at happ
  exact happ
theorem card_compl_firstBlockPositions
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (c : TopExtension a) :
    (firstBlockPositions hp a ha c.1)ᶜ.card =
      p - facetLeftSize hp a ha := by
  rw [Finset.card_compl, card_firstBlockPositions hp a ha c.1, Fintype.card_fin]
noncomputable def topExtensionRightOrderEmb
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (c : TopExtension a) :
    Fin (p - facetLeftSize hp a ha) ↪o Fin p where
  toFun r :=
    ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank
      (a.rank.symm ⟨facetLeftSize hp a ha + r.1, by
        have hr := r.2
        have hk := facetLeftSize_lt hp a ha
        omega⟩)
  inj' := by
    intro r₁ r₂ h
    have h1 := (((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank.injective h)
    have h2 := a.rank.symm.injective h1
    exact Fin.ext (by simp at h2; omega)
  map_rel_iff' := by
    intro r₁ r₂
    have h₁ : facetLeftSize hp a ha + r₁.1 < p := by have := r₁.2; omega
    have h₂ : facetLeftSize hp a ha + r₂.1 < p := by have := r₂.2; omega
    have hside₁ : ¬ (facetLeftSize hp a ha + r₁.1) < facetLeftSize hp a ha := by omega
    have hside₂ : ¬ (facetLeftSize hp a ha + r₂.1) < facetLeftSize hp a ha := by omega
    let i₁ := a.rank.symm ⟨facetLeftSize hp a ha + r₁.1, h₁⟩
    let i₂ := a.rank.symm ⟨facetLeftSize hp a ha + r₂.1, h₂⟩
    have hSB : a.SameBlock i₁ i₂ := by
      rw [sameBlock_iff_same_side hp a ha i₁ i₂]
      simp [i₁, i₂, hside₁, hside₂]
    have hpres := topExtension_preserves_sameBlock_order a c i₁ i₂ hSB
    have hrank_i1 : a.rank i₁ = ⟨facetLeftSize hp a ha + r₁.1, h₁⟩ := by simp [i₁]
    have hrank_i2 : a.rank i₂ = ⟨facetLeftSize hp a ha + r₂.1, h₂⟩ := by simp [i₂]
    rw [hrank_i1, hrank_i2] at hpres
    -- hpres : r₁ < r₂ ↔ (c.1.rank i₁) < (c.1.rank i₂)
    -- Goal is about (c.1.rank i₁).1 ≤ (c.1.rank i₂).1 ↔ r₁ ≤ r₂

    rw [Nat.add_lt_add_iff_left] at hpres
    have hpres_le : ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₁ ≤ ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₂ ↔ r₁ ≤ r₂ := by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | heq
        · left; exact hpres.mpr h
        · right
          have hpres_rev : r₂ < r₁ ↔ (((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₂) < (((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₁) := by
            rcases lt_trichotomy r₁ r₂ with h | h | h
            · -- r₁ < r₂: both sides of iff are false
              have hc : ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₁ < ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₂ := hpres.mp h
              simp [not_lt.mpr (le_of_lt h), not_lt.mpr (le_of_lt hc)]
            · -- r₁ = r₂: both sides of iff are false
              subst h
              simp [heq]
            · -- r₂ < r₁: both sides of iff are true
              have hnot1 : ¬(r₁ < r₂) := not_lt.mpr (le_of_lt h)
              have hnot2 : ¬(((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₁ <
                             ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₂) := by
                intro hc
                exact hnot1 (hpres.mpr hc)
              have hne : (((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₁ ≠
                          ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₂) := by
                intro heq'
                have heq_i : i₁ = i₂ := (((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank.injective heq')
                have : r₁ = r₂ := by
                  have := congr_arg a.rank heq_i
                  simp [hrank_i1, hrank_i2] at this
                  exact Fin.ext (by omega)
                exact lt_irrefl _ (h.trans_le (le_of_eq this))
              rcases lt_trichotomy (((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₁)
                                  (((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i₂) with h' | h' | h'
              · exact False.elim (hnot2 h')
              · exact False.elim (hne h')
              · exact Iff.intro (fun _ => h') (fun _ => h)
          have h1 : ¬(r₁ < r₂) := fun h' => lt_irrefl _ (heq ▸ (hpres.mp h'))
          have h2 : ¬(r₂ < r₁) := fun h' => lt_irrefl _ (heq.symm ▸ (hpres_rev.mp h'))
          exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      · rcases h with h | heq
        · left; exact hpres.mp h
        · right
          have hi : i₁ = i₂ := by simp [i₁, i₂, heq]
          rw [hi]
    exact hpres_le
theorem topExtensionRightOrderEmb_mem
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (c : TopExtension a) (r : Fin (p - facetLeftSize hp a ha)) :
    topExtensionRightOrderEmb hp a ha c r ∈
      (firstBlockPositions hp a ha c.1)ᶜ := by
  rw [Finset.mem_compl]
  apply (rank_mem_firstBlockPositions_iff hp a ha c _).not.mpr
  simp [topExtensionRightOrderEmb]
theorem topExtension_right_rank_eq_orderEmb
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2)
    (c : TopExtension a) (i : Fin p)
    (hi : ¬ (a.rank i).1 < facetLeftSize hp a ha) :
    ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank i =
      (firstBlockPositions hp a ha c.1)ᶜ.orderEmbOfFin
        (card_compl_firstBlockPositions hp a ha c)
        ⟨(a.rank i).1 - facetLeftSize hp a ha, by
          have hirank := (a.rank i).2
          have hk := facetLeftSize_lt hp a ha
          omega⟩ := by
  have hemb :
      topExtensionRightOrderEmb hp a ha c =
        (firstBlockPositions hp a ha c.1)ᶜ.orderEmbOfFin
          (card_compl_firstBlockPositions hp a ha c) :=
    Finset.orderEmbOfFin_unique'
      (card_compl_firstBlockPositions hp a ha c)
      (topExtensionRightOrderEmb_mem hp a ha c)
  let r : Fin (p - facetLeftSize hp a ha) :=
    ⟨(a.rank i).1 - facetLeftSize hp a ha, by
      have hirank := (a.rank i).2
      have hk := facetLeftSize_lt hp a ha
      omega⟩
  have happ := congrArg (fun e => e r) hemb
  have hge : facetLeftSize hp a ha ≤ (a.rank i).1 := Nat.le_of_not_gt hi
  have hlabel :
      a.rank.symm ⟨facetLeftSize hp a ha + ((a.rank i).1 - facetLeftSize hp a ha), by
        have hirank := (a.rank i).2
        omega⟩ = i := by
    apply a.rank.injective
    apply Fin.ext
    simp [Nat.add_sub_of_le hge]
  change ((c.1 : BarredPermutation p).rank
      (a.rank.symm ⟨facetLeftSize hp a ha + r.1, by
        have hr := r.2
        omega⟩)) = _ at happ
  dsimp [r] at happ
  rw [hlabel] at happ
  exact happ
theorem topExtensionToShuffle_injective
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2) :
    Function.Injective (topExtensionToShuffle hp a ha) := by
  have hcomp : ∀ c : TopExtension a,
      shuffleToTopExtension hp a ha (topExtensionToShuffle hp a ha c) = c := by
    intro c
    apply Subtype.ext
    apply BarredPermutation.TopCell.equivPerm.injective
    change shuffleRank hp a ha (topExtensionToShuffle hp a ha c) =
      ((c.1 : BarredPermutation.TopCell p) : BarredPermutation p).rank
    ext i
    by_cases hi : (a.rank i).1 < facetLeftSize hp a ha
    · apply congrArg Fin.val
      exact (shuffleRank_apply_left hp a ha
        (topExtensionToShuffle hp a ha c) i hi).trans
        (topExtension_left_rank_eq_orderEmb hp a ha c i hi).symm
    · apply congrArg Fin.val
      exact (shuffleRank_apply_right hp a ha
        (topExtensionToShuffle hp a ha c) i hi).trans
        (topExtension_right_rank_eq_orderEmb hp a ha c i hi).symm
  intro c c' h
  rw [← hcomp c, ← hcomp c', congrArg (shuffleToTopExtension hp a ha) h]
theorem topExtensionToShuffle_surjective
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2) :
    Function.Surjective (topExtensionToShuffle hp a ha) := by
  intro s
  exact ⟨shuffleToTopExtension hp a ha s,
    topExtensionToShuffle_shuffleToTopExtension hp a ha s⟩
noncomputable def facetShuffleEquiv
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2) :
    TopExtension a ≃ ShuffleIndex p (facetLeftSize hp a ha) :=
  Equiv.ofBijective (topExtensionToShuffle hp a ha)
    ⟨topExtensionToShuffle_injective hp a ha,
      topExtensionToShuffle_surjective hp a ha⟩
theorem facetShuffleBijection (hp : Nat.Prime p) : FacetShuffleBijection hp := by
  intro a ha
  exact (facetShuffleEquiv hp a ha).bijective
theorem facetShuffleCardinality (hp : Nat.Prime p) : FacetShuffleCardinality hp :=
  facetShuffleCardinality_of_bijection hp (facetShuffleBijection hp)
noncomputable def primeActualFiniteIncidenceCycle
    (hp : Nat.Prime p) : FiniteIncidenceCycle (ZMod p) :=
  actualFiniteIncidenceCycle hp (facetShuffleCardinality hp)
end FoxNeuwirth
end NRR


