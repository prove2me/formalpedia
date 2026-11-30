-- Prove2me | Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:12:23.145157+00:00
-- url     : https://prove2.me/theorems/420a7094-23c4-5bfd-a7bf-f943a7d040b3
-- title:
--   Affine Positive Ray Boundary
-- statement:
--   Definitions and structural lemmas for Affine Positive Ray Boundary, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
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
import Theorems.hex_16.hex_44.Thm_NRR_FiniteIncidenceCycle_orbitQuotient_coefficient
import Theorems.hex_bd.hex_8c.Thm_NRR_FiniteIncidenceCycle_orbitQuotient_incidence
import Theorems.hex_05.hex_ec.Thm_NRR_FoxNeuwirthOrderComplex_FaceMap_comp_apply
import Theorems.hex_47.hex_01.Thm_NRR_FoxNeuwirthOrderComplex_FaceMap_id_apply
import Theorems.hex_6e.hex_ed.Thm_NRR_FoxNeuwirthOrderComplex_FoxNeuwirthChain_topChain_apply
import Theorems.hex_fa.hex_47.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_toSimplex_apply
import Theorems.hex_48.hex_fc.Thm_NRR_FoxNeuwirthOrderComplex_Realization_nonneg
import Theorems.hex_bd.hex_65.Thm_NRR_FoxNeuwirthOrderComplex_Realization_sum_eq_one
import Theorems.hex_6a.hex_e2.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_apply
import Theorems.hex_4f.hex_17.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_apply_of_ne
import Theorems.hex_b2.hex_cb.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_self
import Theorems.hex_c0.hex_48.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_segment_one
import Theorems.hex_7c.hex_33.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_segment_zero
import Theorems.hex_5c.hex_9f.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_refinedPoint_vertex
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
import Theorems.hex_fd.hex_fa.Thm_NRR_FoxNeuwirth_cellularObstruction_boundary
import Theorems.hex_54.hex_60.Thm_NRR_FoxNeuwirth_cellularTopCycle_boundary
import Theorems.hex_f7.hex_50.Thm_NRR_FoxNeuwirth_cellularTopCycle_coefficient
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
import Theorems.hex_b3.hex_3d.Thm_NRR_IsPrimeEquivariant_id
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
import Theorems.hex_4b.hex_8f.Thm_NRR_coordinate_eq_zero_iff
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
attribute [local simp] NRR.FiniteIncidenceCycle.orbitQuotient_coefficient
attribute [local simp] NRR.FiniteIncidenceCycle.orbitQuotient_incidence
attribute [local simp] NRR.FoxNeuwirth.card_shuffleIndex
attribute [local simp] NRR.FoxNeuwirth.cellularBoundary_apply
attribute [local simp] NRR.FoxNeuwirth.cellularObstruction_boundary
attribute [local simp] NRR.FoxNeuwirth.cellularTopCycle_boundary
attribute [local simp] NRR.FoxNeuwirth.cellularTopCycle_coefficient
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
attribute [local simp] NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.segment_one
attribute [local simp] NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.segment_zero
attribute [local simp] NRR.FoxNeuwirthOrderComplex.Simplex.refinedPoint_vertex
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
namespace AffinePositiveRayBoundary
variable {p : Nat}
structure VertexMap (p : Nat) where
  value : Fin (p + 1) → Fin p → Real
namespace VertexMap
noncomputable def affineValue
    (V : VertexMap p) (w : StandardSimplex p) : Fin p → Real :=
  fun r => ∑ i : Fin (p + 1), w i * V.value i r
noncomputable def deviation
    (hp : Nat.Prime p) (y : Fin p → Real) (r : Fin (p - 1)) : Real :=
  y (FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.coordinateLabel hp r) -
    y (FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.lastLabel hp)
noncomputable def mean (hp : Nat.Prime p) (y : Fin p → Real) : Real :=
  coordinateMean hp.pos y
noncomputable def facetValue
    (V : VertexMap p) (k : Fin (p + 1)) (i : Fin p) : Fin p → Real :=
  V.value (k.succAbove i)
def augmentedRowEquiv (hp : Nat.Prime p) : Fin p ≃ Fin (p - 1 + 1) :=
  (Fin.castOrderIso (Nat.sub_add_cancel hp.pos).symm).toEquiv
noncomputable def facetMatrix
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1)) :
    Matrix (Fin p) (Fin p) Real :=
  fun r i => Fin.lastCases (1 : Real)
    (fun q => deviation hp (facetValue V k i) q) (augmentedRowEquiv hp r)
noncomputable def facetDeterminant
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1)) : Real :=
  Matrix.det (facetMatrix hp V k)
def facetCoordinateIndex (i : Fin p) : Fin ((p - 1) + 1) :=
  Fin.castLE (by omega) i
noncomputable def facetAffineValue
    (V : VertexMap p) (k : Fin (p + 1))
    (w : StandardSimplex (p - 1)) : Fin p → Real :=
  fun r => ∑ i : Fin p, w (facetCoordinateIndex i) * facetValue V k i r
def FacetHasPositiveRayIntersection
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1)) : Prop :=
  ∃ w : StandardSimplex (p - 1),
    StandardSimplex.IsInterior w ∧
      (∀ r : Fin (p - 1), deviation hp (facetAffineValue V k w) r = 0) ∧
      0 < mean hp (facetAffineValue V k w)
noncomputable instance facetHasPositiveRayIntersectionDecidable
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1)) :
    Decidable (FacetHasPositiveRayIntersection hp V k) :=
  Classical.propDecidable _
noncomputable def facetIndex
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1)) : ZMod p :=
  if FacetHasPositiveRayIntersection hp V k then
    (-1 : ZMod p) ^ k.1 *
      FoxNeuwirthOrderComplex.AffineVertexMap.determinantIndex
        (facetDeterminant hp V k)
  else 0
def AvoidsOrigin (V : VertexMap p) : Prop :=
  ∀ w : StandardSimplex p, affineValue V w ≠ 0
def FacetRegular (hp : Nat.Prime p) (V : VertexMap p) : Prop :=
  ∀ k : Fin (p + 1), facetDeterminant hp V k ≠ 0
def AvoidsCodimTwoDeviationZero (hp : Nat.Prime p) (V : VertexMap p) : Prop :=
  ∀ (w : StandardSimplex p) (i j : Fin (p + 1)), i ≠ j →
    (∀ r : Fin (p - 1), deviation hp (affineValue V w) r = 0) →
      ¬ (w i = 0 ∧ w j = 0)
def AvoidsPositiveRayCodimTwo (hp : Nat.Prime p) (V : VertexMap p) : Prop :=
  ∀ (w : StandardSimplex p) (i j : Fin (p + 1)), i ≠ j →
    (∀ r : Fin (p - 1), deviation hp (affineValue V w) r = 0) →
      0 < mean hp (affineValue V w) → ¬ (w i = 0 ∧ w j = 0)
structure PositiveRayGeneralPosition (hp : Nat.Prime p) (V : VertexMap p) : Prop where
  facetRegular : FacetRegular hp V
  avoidsPositiveRayCodimTwo : AvoidsPositiveRayCodimTwo hp V
  avoidsOrigin : AvoidsOrigin V
structure GeneralPosition (hp : Nat.Prime p) (V : VertexMap p) : Prop where
  facetRegular : FacetRegular hp V
  avoidsCodimTwo : AvoidsCodimTwoDeviationZero hp V
  avoidsOrigin : AvoidsOrigin V
noncomputable def augmentedDeviationMatrix
    (hp : Nat.Prime p) (V : VertexMap p) :
    Matrix (Fin p) (Fin (p + 1)) Real :=
  fun r k => Fin.lastCases (1 : Real)
    (fun q => deviation hp (V.value k) q) (augmentedRowEquiv hp r)
noncomputable def signedMaximalMinor
    (A : Matrix (Fin p) (Fin (p + 1)) Real) (k : Fin (p + 1)) : Real :=
  (-1 : Real) ^ k.1 * Matrix.det (A.submatrix id k.succAbove)
theorem row_dot_signedMaximalMinor_eq_zero
    (A : Matrix (Fin p) (Fin (p + 1)) Real) (r : Fin p) :
    ∑ k : Fin (p + 1), A r k * signedMaximalMinor A k = 0 := by
  classical
  let B : Matrix (Fin (p + 1)) (Fin (p + 1)) Real :=
    fun i k => Fin.cases (A r k) (fun s => A s k) i
  have hrows : B 0 = B r.succ := by
    funext k
    simp [B]
  have hne : (0 : Fin (p + 1)) ≠ r.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hdet : Matrix.det B = 0 := by
    exact Matrix.det_zero_of_row_eq hne hrows
  rw [Matrix.det_succ_row_zero] at hdet
  have hminor : ∀ k : Fin (p + 1),
      Matrix.det (B.submatrix Fin.succ k.succAbove) =
        Matrix.det (A.submatrix id k.succAbove) := by
    intro k
    apply congrArg Matrix.det
    ext i j
    change A i (k.succAbove j) = A i (k.succAbove j)
    rfl
  simpa [signedMaximalMinor, B, hminor, mul_assoc, mul_left_comm, mul_comm] using hdet
theorem augmentedDeviationMatrix_minor
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1)) :
    (augmentedDeviationMatrix hp V).submatrix id k.succAbove = facetMatrix hp V k := by
  ext r i
  simp [augmentedDeviationMatrix, facetMatrix, facetValue]
noncomputable def cofactorDirection
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1)) : Real :=
  (-1 : Real) ^ k.1 * facetDeterminant hp V k
theorem cofactorDirection_eq_signedMaximalMinor
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1)) :
    cofactorDirection hp V k = signedMaximalMinor (augmentedDeviationMatrix hp V) k := by
  rw [cofactorDirection, signedMaximalMinor, facetDeterminant, augmentedDeviationMatrix_minor]
theorem augmentedDeviationMatrix_mul_cofactorDirection_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p) (r : Fin p) :
    ∑ k : Fin (p + 1),
      augmentedDeviationMatrix hp V r k * cofactorDirection hp V k = 0 := by
  simpa only [cofactorDirection_eq_signedMaximalMinor] using
    row_dot_signedMaximalMinor_eq_zero (augmentedDeviationMatrix hp V) r
def constantRow (hp : Nat.Prime p) : Fin p :=
  (augmentedRowEquiv hp).symm (Fin.last (p - 1))
def deviationRow (hp : Nat.Prime p) (q : Fin (p - 1)) : Fin p :=
  (augmentedRowEquiv hp).symm q.castSucc
@[simp] theorem augmentedDeviationMatrix_constantRow
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1)) :
    augmentedDeviationMatrix hp V (constantRow hp) k = 1 := by
  simp [augmentedDeviationMatrix, constantRow, Fin.lastCases]
@[simp] theorem augmentedDeviationMatrix_deviationRow
    (hp : Nat.Prime p) (V : VertexMap p)
    (q : Fin (p - 1)) (k : Fin (p + 1)) :
    augmentedDeviationMatrix hp V (deviationRow hp q) k = deviation hp (V.value k) q := by
  simp [augmentedDeviationMatrix, deviationRow, Fin.lastCases]
theorem sum_cofactorDirection_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p) :
    ∑ k : Fin (p + 1), cofactorDirection hp V k = 0 := by
  simpa using augmentedDeviationMatrix_mul_cofactorDirection_eq_zero
    hp V (constantRow hp)
theorem weighted_deviation_sum_cofactorDirection_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p) (q : Fin (p - 1)) :
    ∑ k : Fin (p + 1),
      cofactorDirection hp V k * deviation hp (V.value k) q = 0 := by
  have h := augmentedDeviationMatrix_mul_cofactorDirection_eq_zero
    hp V (deviationRow hp q)
  simpa [mul_comm] using h
theorem cofactorDirection_ne_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (k : Fin (p + 1)) :
    cofactorDirection hp V k ≠ 0 := by
  unfold cofactorDirection
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hregular k)
@[simp] theorem facetMatrix_zero_apply
    (hp : Nat.Prime p) (V : VertexMap p) (r : Fin p) (i : Fin p) :
    facetMatrix hp V 0 r i = augmentedDeviationMatrix hp V r i.succ := by
  simp [facetMatrix, augmentedDeviationMatrix, facetValue]
theorem eq_zero_of_zero_at_zero_of_augmented_rows_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (z : Fin (p + 1) → Real)
    (hz0 : z 0 = 0)
    (hzrows : ∀ r : Fin p,
      ∑ k : Fin (p + 1), augmentedDeviationMatrix hp V r k * z k = 0) :
    z = 0 := by
  classical
  let zTail : Fin p → Real := fun i => z i.succ
  have hmul : Matrix.mulVec (facetMatrix hp V 0) zTail = 0 := by
    funext r
    have hr := hzrows r
    rw [Fin.sum_univ_succ] at hr
    simp only [hz0, mul_zero, zero_add] at hr
    change (∑ i : Fin p, augmentedDeviationMatrix hp V r i.succ * z i.succ) = 0
    exact hr
  have hdet : Matrix.det (facetMatrix hp V 0) ≠ 0 := by
    simpa [facetDeterminant] using hregular 0
  have htail : zTail = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  funext k
  refine Fin.cases hz0 (fun i => ?_) k
  have hi := congr_fun htail i
  simpa [zTail] using hi
theorem eq_smul_cofactorDirection_of_augmented_rows_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (x : Fin (p + 1) → Real)
    (hx : ∀ r : Fin p,
      ∑ k : Fin (p + 1), augmentedDeviationMatrix hp V r k * x k = 0) :
    ∃ t : Real, x = t • cofactorDirection hp V := by
  classical
  let c : Fin (p + 1) → Real := cofactorDirection hp V
  let t : Real := x 0 / c 0
  let z : Fin (p + 1) → Real := x - t • c
  have hc0 : c 0 ≠ 0 := by
    simpa [c] using cofactorDirection_ne_zero hp V hregular 0
  have hz0 : z 0 = 0 := by
    simp [z, t, hc0]
  have hzrows : ∀ r : Fin p,
      ∑ k : Fin (p + 1), augmentedDeviationMatrix hp V r k * z k = 0 := by
    intro r
    calc
      ∑ k : Fin (p + 1), augmentedDeviationMatrix hp V r k * z k =
          ∑ k : Fin (p + 1),
            (augmentedDeviationMatrix hp V r k * x k -
              t * (augmentedDeviationMatrix hp V r k * c k)) := by
                apply Finset.sum_congr rfl
                intro k hk
                simp [z]
                ring
      _ = (∑ k : Fin (p + 1), augmentedDeviationMatrix hp V r k * x k) -
            ∑ k : Fin (p + 1),
              t * (augmentedDeviationMatrix hp V r k * c k) :=
              by rw [Finset.sum_sub_distrib]
      _ = (∑ k : Fin (p + 1), augmentedDeviationMatrix hp V r k * x k) -
            t * (∑ k : Fin (p + 1),
              augmentedDeviationMatrix hp V r k * c k) := by
              rw [Finset.mul_sum]
      _ = 0 := by
        rw [hx r]
        have hc : ∑ k : Fin (p + 1),
            augmentedDeviationMatrix hp V r k * c k = 0 := by
          simpa [c] using
            augmentedDeviationMatrix_mul_cofactorDirection_eq_zero hp V r
        rw [hc]
        ring
  have hz : z = 0 :=
    eq_zero_of_zero_at_zero_of_augmented_rows_eq_zero hp V hregular z hz0 hzrows
  refine ⟨t, ?_⟩
  have hsub : x - t • c = 0 := by
    simpa [z] using hz
  simpa [c] using sub_eq_zero.mp hsub
theorem eq_constantRow_or_eq_deviationRow
    (hp : Nat.Prime p) (r : Fin p) :
    r = constantRow hp ∨ ∃ q : Fin (p - 1), r = deviationRow hp q := by
  have hp0 : 0 < p := hp.pos
  by_cases hlast : r.1 = p - 1
  · left
    apply Fin.ext
    simp [constantRow, augmentedRowEquiv, hlast]
  · right
    have hrlt : r.1 < p - 1 := by omega
    let q : Fin (p - 1) := ⟨r.1, hrlt⟩
    refine ⟨q, ?_⟩
    apply Fin.ext
    simp [deviationRow, augmentedRowEquiv, q]
theorem deviation_affineValue_eq_weighted_sum
    (hp : Nat.Prime p) (V : VertexMap p) (w : StandardSimplex p)
    (q : Fin (p - 1)) :
    deviation hp (affineValue V w) q =
      ∑ k : Fin (p + 1), w k * deviation hp (V.value k) q := by
  unfold deviation affineValue
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring
theorem coordinate_eq_lastLabel_of_deviation_eq_zero
    (hp : Nat.Prime p) (y : Fin p → Real)
    (hdev : ∀ q : Fin (p - 1), deviation hp y q = 0)
    (i : Fin p) :
    y i = y (FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.lastLabel hp) := by
  by_cases hi : i = FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.lastLabel hp
  · simpa [hi]
  · obtain ⟨q, hq⟩ : ∃ q : Fin (p - 1),
        FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.coordinateLabel hp q = i := by
      have hiSet : i ∈ {x : Fin p |
          x ≠ FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.lastLabel hp} := hi
      rw [← FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.coordinateLabel_range hp] at hiSet
      exact hiSet
    subst i
    have hqzero := hdev q
    unfold deviation at hqzero
    linarith
theorem mean_eq_lastLabel_of_deviation_eq_zero
    (hp : Nat.Prime p) (y : Fin p → Real)
    (hdev : ∀ q : Fin (p - 1), deviation hp y q = 0) :
    mean hp y = y (FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.lastLabel hp) := by
  have hall : ∀ i : Fin p,
      y i = y (FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.lastLabel hp) :=
    coordinate_eq_lastLabel_of_deviation_eq_zero hp y hdev
  unfold mean coordinateMean
  simp [hall, hp.ne_zero]
theorem coordinateDeviation_eq_zero_of_deviation_eq_zero
    (hp : Nat.Prime p) (y : Fin p → Real)
    (hdev : ∀ q : Fin (p - 1), deviation hp y q = 0) :
    coordinateDeviation hp.pos y = 0 := by
  apply ZeroSum.ext
  intro i
  rw [coordinateDeviation_apply]
  change y i - coordinateMean hp.pos y = 0
  rw [show coordinateMean hp.pos y =
      y (FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.lastLabel hp) from
    mean_eq_lastLabel_of_deviation_eq_zero hp y hdev]
  exact sub_eq_zero.mpr
    (coordinate_eq_lastLabel_of_deviation_eq_zero hp y hdev i)
theorem coordinate_eq_zero_of_deviation_eq_zero_of_mean_eq_zero
    (hp : Nat.Prime p) (y : Fin p → Real)
    (hdev : ∀ q : Fin (p - 1), deviation hp y q = 0)
    (hmean : mean hp y = 0) :
    y = 0 := by
  apply (coordinate_eq_zero_iff hp.pos y).2
  exact ⟨coordinateDeviation_eq_zero_of_deviation_eq_zero hp y hdev,
    by simpa [mean] using hmean⟩
theorem mean_affineValue_eq_weighted_sum
    (hp : Nat.Prime p) (V : VertexMap p) (w : StandardSimplex p) :
    mean hp (affineValue V w) =
      ∑ k : Fin (p + 1), w k * mean hp (V.value k) := by
  have haffine : affineValue V w =
      ∑ k : Fin (p + 1), w k • V.value k := by
    funext r
    simp [affineValue]
  rw [haffine]
  simp [mean]
theorem sub_eq_smul_cofactorDirection_of_deviation_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (w₀ w₁ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0)
    (hw₁ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₁) q = 0) :
    ∃ t : Real,
      (fun k : Fin (p + 1) => w₁ k - w₀ k) =
        t • cofactorDirection hp V := by
  refine eq_smul_cofactorDirection_of_augmented_rows_eq_zero hp V hregular
    (fun k : Fin (p + 1) => w₁ k - w₀ k) ?_
  intro r
  rcases eq_constantRow_or_eq_deviationRow hp r with hr | ⟨q, hr⟩
  · subst r
    calc
      ∑ k : Fin (p + 1),
          augmentedDeviationMatrix hp V (constantRow hp) k * (w₁ k - w₀ k) =
          ∑ k : Fin (p + 1), (w₁ k - w₀ k) := by simp
      _ = (∑ k : Fin (p + 1), w₁ k) - ∑ k : Fin (p + 1), w₀ k :=
        by rw [Finset.sum_sub_distrib]
      _ = 0 := by
        rw [StandardSimplex.sum_eq_one, StandardSimplex.sum_eq_one]
        ring
  · subst r
    calc
      ∑ k : Fin (p + 1),
          augmentedDeviationMatrix hp V (deviationRow hp q) k * (w₁ k - w₀ k) =
          ∑ k : Fin (p + 1),
            (w₁ k * deviation hp (V.value k) q -
              w₀ k * deviation hp (V.value k) q) := by
                apply Finset.sum_congr rfl
                intro k hk
                rw [augmentedDeviationMatrix_deviationRow]
                ring
      _ = (∑ k : Fin (p + 1), w₁ k * deviation hp (V.value k) q) -
            ∑ k : Fin (p + 1), w₀ k * deviation hp (V.value k) q :=
              by rw [Finset.sum_sub_distrib]
      _ = deviation hp (affineValue V w₁) q -
            deviation hp (affineValue V w₀) q := by
              rw [deviation_affineValue_eq_weighted_sum,
                deviation_affineValue_eq_weighted_sum]
      _ = 0 := by rw [hw₁ q, hw₀ q, sub_self]
noncomputable def lineCoordinate
    (hp : Nat.Prime p) (V : VertexMap p)
    (w : StandardSimplex p) (t : Real) (k : Fin (p + 1)) : Real :=
  w k + t * cofactorDirection hp V k
def LineFeasible
    (hp : Nat.Prime p) (V : VertexMap p)
    (w : StandardSimplex p) (t : Real) : Prop :=
  ∀ k : Fin (p + 1), 0 ≤ lineCoordinate hp V w t k
noncomputable def positiveCofactorIndices
    (hp : Nat.Prime p) (V : VertexMap p) : Finset (Fin (p + 1)) :=
  Finset.univ.filter fun k => 0 < cofactorDirection hp V k
noncomputable def negativeCofactorIndices
    (hp : Nat.Prime p) (V : VertexMap p) : Finset (Fin (p + 1)) :=
  Finset.univ.filter fun k => cofactorDirection hp V k < 0
theorem exists_pos_cofactorDirection
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) :
    ∃ k : Fin (p + 1), 0 < cofactorDirection hp V k := by
  by_contra h
  push Not at h
  have hstrict : cofactorDirection hp V 0 < 0 :=
    lt_of_le_of_ne (h 0) (cofactorDirection_ne_zero hp V hregular 0)
  have hsumneg :
      (∑ k : Fin (p + 1), cofactorDirection hp V k) < 0 :=
    Finset.sum_neg' (fun k _ => h k) ⟨0, by simpa using hstrict⟩
  rw [sum_cofactorDirection_eq_zero] at hsumneg
  exact (lt_irrefl 0) hsumneg
theorem exists_neg_cofactorDirection
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) :
    ∃ k : Fin (p + 1), cofactorDirection hp V k < 0 := by
  by_contra h
  push Not at h
  have hstrict : 0 < cofactorDirection hp V 0 :=
    lt_of_le_of_ne (h 0) (Ne.symm (cofactorDirection_ne_zero hp V hregular 0))
  have hsumpos :
      0 < ∑ k : Fin (p + 1), cofactorDirection hp V k :=
    Finset.sum_pos' (fun k _ => h k) ⟨0, by simpa using hstrict⟩
  rw [sum_cofactorDirection_eq_zero] at hsumpos
  exact (lt_irrefl 0) hsumpos
theorem positiveCofactorIndices_nonempty
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) :
    (positiveCofactorIndices hp V).Nonempty := by
  rcases exists_pos_cofactorDirection hp V hregular with ⟨k, hk⟩
  exact ⟨k, by simp [positiveCofactorIndices, hk]⟩
theorem negativeCofactorIndices_nonempty
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) :
    (negativeCofactorIndices hp V).Nonempty := by
  rcases exists_neg_cofactorDirection hp V hregular with ⟨k, hk⟩
  exact ⟨k, by simp [negativeCofactorIndices, hk]⟩
noncomputable def positiveThresholds
    (hp : Nat.Prime p) (V : VertexMap p) (w : StandardSimplex p) : Finset Real :=
  (positiveCofactorIndices hp V).image fun k =>
    -w k / cofactorDirection hp V k
noncomputable def negativeThresholds
    (hp : Nat.Prime p) (V : VertexMap p) (w : StandardSimplex p) : Finset Real :=
  (negativeCofactorIndices hp V).image fun k =>
    -w k / cofactorDirection hp V k
theorem positiveThresholds_nonempty
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    (positiveThresholds hp V w).Nonempty := by
  classical
  rcases positiveCofactorIndices_nonempty hp V hregular with ⟨k, hk⟩
  refine ⟨-w k / cofactorDirection hp V k, ?_⟩
  exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
theorem negativeThresholds_nonempty
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    (negativeThresholds hp V w).Nonempty := by
  classical
  rcases negativeCofactorIndices_nonempty hp V hregular with ⟨k, hk⟩
  refine ⟨-w k / cofactorDirection hp V k, ?_⟩
  exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
noncomputable def lowerParameter
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) : Real :=
  (positiveThresholds hp V w).max'
    (positiveThresholds_nonempty hp V hregular w)
noncomputable def upperParameter
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) : Real :=
  (negativeThresholds hp V w).min'
    (negativeThresholds_nonempty hp V hregular w)
theorem positive_threshold_le_lowerParameter
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p)
    (k : Fin (p + 1)) (hk : 0 < cofactorDirection hp V k) :
    -w k / cofactorDirection hp V k ≤ lowerParameter hp V hregular w := by
  classical
  apply Finset.le_max'
  exact Finset.mem_image.mpr
    ⟨k, by simp [positiveCofactorIndices, hk], rfl⟩
theorem upperParameter_le_negative_threshold
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p)
    (k : Fin (p + 1)) (hk : cofactorDirection hp V k < 0) :
    upperParameter hp V hregular w ≤ -w k / cofactorDirection hp V k := by
  classical
  apply Finset.min'_le
  exact Finset.mem_image.mpr
    ⟨k, by simp [negativeCofactorIndices, hk], rfl⟩
theorem lowerParameter_spec
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    ∃ k : Fin (p + 1),
      0 < cofactorDirection hp V k ∧
        lowerParameter hp V hregular w = -w k / cofactorDirection hp V k := by
  classical
  have hm : lowerParameter hp V hregular w ∈ positiveThresholds hp V w := by
    exact Finset.max'_mem _ _
  rcases Finset.mem_image.mp hm with ⟨k, hk, hvalue⟩
  refine ⟨k, ?_, hvalue.symm⟩
  simpa [positiveCofactorIndices] using hk
theorem upperParameter_spec
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    ∃ k : Fin (p + 1),
      cofactorDirection hp V k < 0 ∧
        upperParameter hp V hregular w = -w k / cofactorDirection hp V k := by
  classical
  have hm : upperParameter hp V hregular w ∈ negativeThresholds hp V w := by
    exact Finset.min'_mem _ _
  rcases Finset.mem_image.mp hm with ⟨k, hk, hvalue⟩
  refine ⟨k, ?_, hvalue.symm⟩
  simpa [negativeCofactorIndices] using hk
theorem lineCoordinate_nonneg_iff_of_pos
    (hp : Nat.Prime p) (V : VertexMap p)
    (w : StandardSimplex p) (t : Real) (k : Fin (p + 1))
    (hk : 0 < cofactorDirection hp V k) :
    0 ≤ lineCoordinate hp V w t k ↔
      -w k / cofactorDirection hp V k ≤ t := by
  unfold lineCoordinate
  constructor
  · intro h
    apply (div_le_iff₀ hk).2
    linarith
  · intro h
    have h' := (div_le_iff₀ hk).1 h
    linarith
theorem lineCoordinate_nonneg_iff_of_neg
    (hp : Nat.Prime p) (V : VertexMap p)
    (w : StandardSimplex p) (t : Real) (k : Fin (p + 1))
    (hk : cofactorDirection hp V k < 0) :
    0 ≤ lineCoordinate hp V w t k ↔
      t ≤ -w k / cofactorDirection hp V k := by
  unfold lineCoordinate
  constructor
  · intro h
    apply (le_div_iff_of_neg hk).2
    linarith
  · intro h
    have h' := (le_div_iff_of_neg hk).1 h
    linarith
theorem lineFeasible_iff_mem_Icc
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) (t : Real) :
    LineFeasible hp V w t ↔
      t ∈ Set.Icc (lowerParameter hp V hregular w)
        (upperParameter hp V hregular w) := by
  classical
  constructor
  · intro ht
    constructor
    · refine Finset.max'_le _ _ t ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hkpos : 0 < cofactorDirection hp V k := by
        simpa [positiveCofactorIndices] using hk
      exact (lineCoordinate_nonneg_iff_of_pos hp V w t k hkpos).1 (ht k)
    · refine Finset.le_min' _ _ t ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hkneg : cofactorDirection hp V k < 0 := by
        simpa [negativeCofactorIndices] using hk
      exact (lineCoordinate_nonneg_iff_of_neg hp V w t k hkneg).1 (ht k)
  · rintro ⟨hlower, hupper⟩ k
    rcases lt_trichotomy (cofactorDirection hp V k) 0 with hkneg | hkzero | hkpos
    · apply (lineCoordinate_nonneg_iff_of_neg hp V w t k hkneg).2
      exact hupper.trans
        (upperParameter_le_negative_threshold hp V hregular w k hkneg)
    · exact False.elim
        (cofactorDirection_ne_zero hp V hregular k hkzero)
    · apply (lineCoordinate_nonneg_iff_of_pos hp V w t k hkpos).2
      exact (positive_threshold_le_lowerParameter hp V hregular w k hkpos).trans hlower
theorem lineFeasible_zero
    (hp : Nat.Prime p) (V : VertexMap p) (w : StandardSimplex p) :
    LineFeasible hp V w 0 := by
  intro k
  simpa [lineCoordinate] using w.nonneg k
theorem lowerParameter_le_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    lowerParameter hp V hregular w ≤ 0 := by
  exact ((lineFeasible_iff_mem_Icc hp V hregular w 0).1
    (lineFeasible_zero hp V w)).1
theorem zero_le_upperParameter
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    0 ≤ upperParameter hp V hregular w := by
  exact ((lineFeasible_iff_mem_Icc hp V hregular w 0).1
    (lineFeasible_zero hp V w)).2
theorem lowerParameter_le_upperParameter
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    lowerParameter hp V hregular w ≤ upperParameter hp V hregular w :=
  (lowerParameter_le_zero hp V hregular w).trans
    (zero_le_upperParameter hp V hregular w)
theorem lowerParameter_feasible
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    LineFeasible hp V w (lowerParameter hp V hregular w) := by
  apply (lineFeasible_iff_mem_Icc hp V hregular w _).2
  exact ⟨le_rfl, lowerParameter_le_upperParameter hp V hregular w⟩
theorem upperParameter_feasible
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    LineFeasible hp V w (upperParameter hp V hregular w) := by
  apply (lineFeasible_iff_mem_Icc hp V hregular w _).2
  exact ⟨lowerParameter_le_upperParameter hp V hregular w, le_rfl⟩
noncomputable def lowerEndpointIndex
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) : Fin (p + 1) :=
  Classical.choose (lowerParameter_spec hp V hregular w)
noncomputable def upperEndpointIndex
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) : Fin (p + 1) :=
  Classical.choose (upperParameter_spec hp V hregular w)
theorem lowerEndpointIndex_pos
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    0 < cofactorDirection hp V (lowerEndpointIndex hp V hregular w) :=
  (Classical.choose_spec (lowerParameter_spec hp V hregular w)).1
theorem upperEndpointIndex_neg
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    cofactorDirection hp V (upperEndpointIndex hp V hregular w) < 0 :=
  (Classical.choose_spec (upperParameter_spec hp V hregular w)).1
theorem lowerParameter_eq_threshold
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    lowerParameter hp V hregular w =
      -w (lowerEndpointIndex hp V hregular w) /
        cofactorDirection hp V (lowerEndpointIndex hp V hregular w) :=
  (Classical.choose_spec (lowerParameter_spec hp V hregular w)).2
theorem upperParameter_eq_threshold
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    upperParameter hp V hregular w =
      -w (upperEndpointIndex hp V hregular w) /
        cofactorDirection hp V (upperEndpointIndex hp V hregular w) :=
  (Classical.choose_spec (upperParameter_spec hp V hregular w)).2
theorem lowerEndpoint_coordinate_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    lineCoordinate hp V w (lowerParameter hp V hregular w)
      (lowerEndpointIndex hp V hregular w) = 0 := by
  have hc : cofactorDirection hp V (lowerEndpointIndex hp V hregular w) ≠ 0 :=
    cofactorDirection_ne_zero hp V hregular _
  rw [lineCoordinate, lowerParameter_eq_threshold]
  field_simp [hc] ; ring
theorem upperEndpoint_coordinate_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    lineCoordinate hp V w (upperParameter hp V hregular w)
      (upperEndpointIndex hp V hregular w) = 0 := by
  have hc : cofactorDirection hp V (upperEndpointIndex hp V hregular w) ≠ 0 :=
    cofactorDirection_ne_zero hp V hregular _
  rw [lineCoordinate, upperParameter_eq_threshold]
  field_simp [hc] ; ring
noncomputable def lineSimplexPoint
    (hp : Nat.Prime p) (V : VertexMap p) (w : StandardSimplex p)
    (t : Real) (ht : LineFeasible hp V w t) : StandardSimplex p :=
  ⟨fun k => lineCoordinate hp V w t k,
    ⟨ht, by
      calc
        ∑ k : Fin (p + 1), lineCoordinate hp V w t k =
            ∑ k : Fin (p + 1),
              (w k + t * cofactorDirection hp V k) := by rfl
        _ = (∑ k : Fin (p + 1), w k) +
              ∑ k : Fin (p + 1), t * cofactorDirection hp V k :=
            Finset.sum_add_distrib
        _ = (∑ k : Fin (p + 1), w k) +
              t * (∑ k : Fin (p + 1), cofactorDirection hp V k) := by
            rw [Finset.mul_sum]
        _ = 1 := by
          rw [StandardSimplex.sum_eq_one, sum_cofactorDirection_eq_zero]
          ring⟩⟩
@[simp] theorem lineSimplexPoint_apply
    (hp : Nat.Prime p) (V : VertexMap p) (w : StandardSimplex p)
    (t : Real) (ht : LineFeasible hp V w t) (k : Fin (p + 1)) :
    lineSimplexPoint hp V w t ht k = lineCoordinate hp V w t k :=
  rfl
theorem lineCoordinate_eq_of_sub_eq_smul_cofactorDirection
    (hp : Nat.Prime p) (V : VertexMap p)
    (w₀ w₁ : StandardSimplex p) (t : Real)
    (hsub : (fun k : Fin (p + 1) => w₁ k - w₀ k) =
      t • cofactorDirection hp V) (k : Fin (p + 1)) :
    lineCoordinate hp V w₀ t k = w₁ k := by
  have hk := congrFun hsub k
  have hk' : w₁ k - w₀ k = t * cofactorDirection hp V k := by
    simpa using hk
  unfold lineCoordinate
  linarith
theorem exists_lineSimplexPoint_eq_of_deviation_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (w₀ w₁ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0)
    (hw₁ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₁) q = 0) :
    ∃ t : Real, ∃ ht : LineFeasible hp V w₀ t,
      w₁ = lineSimplexPoint hp V w₀ t ht := by
  obtain ⟨t, hsub⟩ :=
    sub_eq_smul_cofactorDirection_of_deviation_eq_zero hp V hregular w₀ w₁ hw₀ hw₁
  have hcoord : ∀ k : Fin (p + 1), lineCoordinate hp V w₀ t k = w₁ k :=
    lineCoordinate_eq_of_sub_eq_smul_cofactorDirection hp V w₀ w₁ t hsub
  have ht : LineFeasible hp V w₀ t := by
    intro k
    rw [hcoord k]
    exact w₁.nonneg k
  refine ⟨t, ht, ?_⟩
  apply Subtype.ext
  funext k
  exact (hcoord k).symm
theorem lineSimplexPoint_deviation_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p) (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (t : Real) (ht : LineFeasible hp V w t) (q : Fin (p - 1)) :
    deviation hp (affineValue V (lineSimplexPoint hp V w t ht)) q = 0 := by
  rw [deviation_affineValue_eq_weighted_sum]
  calc
    ∑ k : Fin (p + 1),
        lineSimplexPoint hp V w t ht k * deviation hp (V.value k) q =
        ∑ k : Fin (p + 1),
          (w k * deviation hp (V.value k) q +
            t * (cofactorDirection hp V k * deviation hp (V.value k) q)) := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [lineSimplexPoint_apply, lineCoordinate]
              ring
    _ = (∑ k : Fin (p + 1), w k * deviation hp (V.value k) q) +
          ∑ k : Fin (p + 1),
            t * (cofactorDirection hp V k * deviation hp (V.value k) q) :=
          Finset.sum_add_distrib
    _ = deviation hp (affineValue V w) q +
          t * (∑ k : Fin (p + 1),
            cofactorDirection hp V k * deviation hp (V.value k) q) := by
          rw [deviation_affineValue_eq_weighted_sum, Finset.mul_sum]
    _ = 0 := by
      rw [hw q, weighted_deviation_sum_cofactorDirection_eq_zero]
      ring
noncomputable def cofactorMeanSlope
    (hp : Nat.Prime p) (V : VertexMap p) : Real :=
  ∑ k : Fin (p + 1), cofactorDirection hp V k * mean hp (V.value k)
theorem lineSimplexPoint_mean_eq
    (hp : Nat.Prime p) (V : VertexMap p) (w : StandardSimplex p)
    (t : Real) (ht : LineFeasible hp V w t) :
    mean hp (affineValue V (lineSimplexPoint hp V w t ht)) =
      mean hp (affineValue V w) + t * cofactorMeanSlope hp V := by
  rw [mean_affineValue_eq_weighted_sum]
  calc
    ∑ k : Fin (p + 1),
        lineSimplexPoint hp V w t ht k * mean hp (V.value k) =
        ∑ k : Fin (p + 1),
          (w k * mean hp (V.value k) +
            t * (cofactorDirection hp V k * mean hp (V.value k))) := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [lineSimplexPoint_apply, lineCoordinate]
              ring
    _ = (∑ k : Fin (p + 1), w k * mean hp (V.value k)) +
          ∑ k : Fin (p + 1),
            t * (cofactorDirection hp V k * mean hp (V.value k)) :=
          Finset.sum_add_distrib
    _ = mean hp (affineValue V w) + t * cofactorMeanSlope hp V := by
          rw [← mean_affineValue_eq_weighted_sum, ← Finset.mul_sum]
          rfl
theorem mean_ne_zero_of_deviation_eq_zero_of_avoidsOrigin
    (hp : Nat.Prime p) (V : VertexMap p)
    (havoid : AvoidsOrigin V) (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0) :
    mean hp (affineValue V w) ≠ 0 := by
  intro hmean
  apply havoid w
  exact coordinate_eq_zero_of_deviation_eq_zero_of_mean_eq_zero
    hp (affineValue V w) hw hmean
theorem lineSimplexPoint_mean_ne_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (havoid : AvoidsOrigin V) (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (t : Real) (ht : LineFeasible hp V w t) :
    mean hp (affineValue V (lineSimplexPoint hp V w t ht)) ≠ 0 := by
  apply mean_ne_zero_of_deviation_eq_zero_of_avoidsOrigin hp V havoid
  intro q
  exact lineSimplexPoint_deviation_eq_zero hp V w hw t ht q
theorem exists_affine_zero_between_of_opposite_signs
    (a b t₀ t₁ : Real) (ht : t₀ ≤ t₁)
    (hopposite :
      (a + t₀ * b < 0 ∧ 0 < a + t₁ * b) ∨
        (0 < a + t₀ * b ∧ a + t₁ * b < 0)) :
    ∃ t : Real, t ∈ Set.Icc t₀ t₁ ∧ a + t * b = 0 := by
  rcases hopposite with hnegpos | hposneg
  · have hb : 0 < b := by
      by_contra h
      have hbnonpos : b ≤ 0 := le_of_not_gt h
      have hmul : (t₁ - t₀) * b ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) hbnonpos
      nlinarith
    refine ⟨-a / b, ⟨?_, ?_⟩, ?_⟩
    · apply le_of_lt
      apply (lt_div_iff₀ hb).2
      linarith
    · apply le_of_lt
      apply (div_lt_iff₀ hb).2
      linarith
    · field_simp [ne_of_gt hb] ; ring
  · have hb : b < 0 := by
      by_contra h
      have hbnonneg : 0 ≤ b := le_of_not_gt h
      have hmul : 0 ≤ (t₁ - t₀) * b :=
        mul_nonneg (sub_nonneg.mpr ht) hbnonneg
      nlinarith
    refine ⟨-a / b, ⟨?_, ?_⟩, ?_⟩
    · apply le_of_lt
      apply (lt_div_iff_of_neg hb).2
      linarith
    · apply le_of_lt
      apply (div_lt_iff_of_neg hb).2
      linarith
    · field_simp [ne_of_lt hb] ; ring
theorem lineSimplexPoint_mean_pos_iff_of_le
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (havoid : AvoidsOrigin V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (t₀ t₁ : Real) (ht₀ : LineFeasible hp V w t₀)
    (ht₁ : LineFeasible hp V w t₁) (ht : t₀ ≤ t₁) :
    0 < mean hp (affineValue V (lineSimplexPoint hp V w t₀ ht₀)) ↔
      0 < mean hp (affineValue V (lineSimplexPoint hp V w t₁ ht₁)) := by
  let a : Real := mean hp (affineValue V w)
  let b : Real := cofactorMeanSlope hp V
  let m₀ : Real := mean hp (affineValue V (lineSimplexPoint hp V w t₀ ht₀))
  let m₁ : Real := mean hp (affineValue V (lineSimplexPoint hp V w t₁ ht₁))
  have hm₀ : m₀ = a + t₀ * b := by
    simpa [a, b, m₀] using lineSimplexPoint_mean_eq hp V w t₀ ht₀
  have hm₁ : m₁ = a + t₁ * b := by
    simpa [a, b, m₁] using lineSimplexPoint_mean_eq hp V w t₁ ht₁
  have hm₀ne : m₀ ≠ 0 := by
    simpa [m₀] using lineSimplexPoint_mean_ne_zero hp V havoid w hw t₀ ht₀
  have hm₁ne : m₁ ≠ 0 := by
    simpa [m₁] using lineSimplexPoint_mean_ne_zero hp V havoid w hw t₁ ht₁
  have hzeroImpossible : ¬ ((m₀ < 0 ∧ 0 < m₁) ∨ (0 < m₀ ∧ m₁ < 0)) := by
    intro hopposite
    have hopposite' :
        (a + t₀ * b < 0 ∧ 0 < a + t₁ * b) ∨
          (0 < a + t₀ * b ∧ a + t₁ * b < 0) := by
      rw [hm₀, hm₁] at hopposite
      exact hopposite
    rcases exists_affine_zero_between_of_opposite_signs a b t₀ t₁ ht hopposite' with
      ⟨t, htbetween, hmeanZero⟩
    have ht₀Icc := (lineFeasible_iff_mem_Icc hp V hregular w t₀).1 ht₀
    have ht₁Icc := (lineFeasible_iff_mem_Icc hp V hregular w t₁).1 ht₁
    have htfeasible : LineFeasible hp V w t := by
      apply (lineFeasible_iff_mem_Icc hp V hregular w t).2
      exact ⟨ht₀Icc.1.trans htbetween.1, htbetween.2.trans ht₁Icc.2⟩
    have hlineMeanZero :
        mean hp (affineValue V (lineSimplexPoint hp V w t htfeasible)) = 0 := by
      rw [lineSimplexPoint_mean_eq]
      simpa [a, b] using hmeanZero
    exact (lineSimplexPoint_mean_ne_zero hp V havoid w hw t htfeasible) hlineMeanZero
  constructor
  · intro hm₀pos
    have hm₁nonneg : 0 ≤ m₁ := by
      by_contra hm₁neg
      exact hzeroImpossible (Or.inr ⟨hm₀pos, lt_of_not_ge hm₁neg⟩)
    exact lt_of_le_of_ne hm₁nonneg (Ne.symm hm₁ne)
  · intro hm₁pos
    have hm₀nonneg : 0 ≤ m₀ := by
      by_contra hm₀neg
      exact hzeroImpossible (Or.inl ⟨lt_of_not_ge hm₀neg, hm₁pos⟩)
    exact lt_of_le_of_ne hm₀nonneg (Ne.symm hm₀ne)
theorem lineSimplexPoint_mean_pos_iff
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (havoid : AvoidsOrigin V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (t₀ t₁ : Real) (ht₀ : LineFeasible hp V w t₀)
    (ht₁ : LineFeasible hp V w t₁) :
    0 < mean hp (affineValue V (lineSimplexPoint hp V w t₀ ht₀)) ↔
      0 < mean hp (affineValue V (lineSimplexPoint hp V w t₁ ht₁)) := by
  by_cases ht : t₀ ≤ t₁
  · exact lineSimplexPoint_mean_pos_iff_of_le hp V hregular havoid w hw
      t₀ t₁ ht₀ ht₁ ht
  · exact (lineSimplexPoint_mean_pos_iff_of_le hp V hregular havoid w hw
      t₁ t₀ ht₁ ht₀ (le_of_not_ge ht)).symm
theorem lowerEndpoint_unique_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (j : Fin (p + 1))
    (hj : lineCoordinate hp V w (lowerParameter hp V hregular w) j = 0) :
    j = lowerEndpointIndex hp V hregular w := by
  by_contra hne
  let ht := lowerParameter_feasible hp V hregular w
  let wLower := lineSimplexPoint hp V w (lowerParameter hp V hregular w) ht
  have hdev : ∀ q : Fin (p - 1),
      deviation hp (affineValue V wLower) q = 0 := by
    intro q
    exact lineSimplexPoint_deviation_eq_zero hp V w hw _ ht q
  exact hcodim wLower j (lowerEndpointIndex hp V hregular w) hne hdev
    ⟨by simpa [wLower] using hj,
      by simpa [wLower] using lowerEndpoint_coordinate_eq_zero hp V hregular w⟩
theorem upperEndpoint_unique_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (j : Fin (p + 1))
    (hj : lineCoordinate hp V w (upperParameter hp V hregular w) j = 0) :
    j = upperEndpointIndex hp V hregular w := by
  by_contra hne
  let ht := upperParameter_feasible hp V hregular w
  let wUpper := lineSimplexPoint hp V w (upperParameter hp V hregular w) ht
  have hdev : ∀ q : Fin (p - 1),
      deviation hp (affineValue V wUpper) q = 0 := by
    intro q
    exact lineSimplexPoint_deviation_eq_zero hp V w hw _ ht q
  exact hcodim wUpper j (upperEndpointIndex hp V hregular w) hne hdev
    ⟨by simpa [wUpper] using hj,
      by simpa [wUpper] using upperEndpoint_coordinate_eq_zero hp V hregular w⟩
theorem lowerEndpoint_unique_zero_of_positiveMean
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsPositiveRayCodimTwo hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (hmean : 0 < mean hp
      (affineValue V (lineSimplexPoint hp V w
        (lowerParameter hp V hregular w)
        (lowerParameter_feasible hp V hregular w))))
    (j : Fin (p + 1))
    (hj : lineCoordinate hp V w (lowerParameter hp V hregular w) j = 0) :
    j = lowerEndpointIndex hp V hregular w := by
  by_contra hne
  let ht := lowerParameter_feasible hp V hregular w
  let wLower := lineSimplexPoint hp V w (lowerParameter hp V hregular w) ht
  have hdev : ∀ q : Fin (p - 1),
      deviation hp (affineValue V wLower) q = 0 := by
    intro q
    exact lineSimplexPoint_deviation_eq_zero hp V w hw _ ht q
  exact hcodim wLower j (lowerEndpointIndex hp V hregular w) hne hdev
    (by simpa [wLower] using hmean)
    ⟨by simpa [wLower] using hj,
      by simpa [wLower] using lowerEndpoint_coordinate_eq_zero hp V hregular w⟩
theorem upperEndpoint_unique_zero_of_positiveMean
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsPositiveRayCodimTwo hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (hmean : 0 < mean hp
      (affineValue V (lineSimplexPoint hp V w
        (upperParameter hp V hregular w)
        (upperParameter_feasible hp V hregular w))))
    (j : Fin (p + 1))
    (hj : lineCoordinate hp V w (upperParameter hp V hregular w) j = 0) :
    j = upperEndpointIndex hp V hregular w := by
  by_contra hne
  let ht := upperParameter_feasible hp V hregular w
  let wUpper := lineSimplexPoint hp V w (upperParameter hp V hregular w) ht
  have hdev : ∀ q : Fin (p - 1),
      deviation hp (affineValue V wUpper) q = 0 := by
    intro q
    exact lineSimplexPoint_deviation_eq_zero hp V w hw _ ht q
  exact hcodim wUpper j (upperEndpointIndex hp V hregular w) hne hdev
    (by simpa [wUpper] using hmean)
    ⟨by simpa [wUpper] using hj,
      by simpa [wUpper] using upperEndpoint_coordinate_eq_zero hp V hregular w⟩
theorem lowerEndpoint_coordinate_pos_of_ne_of_positiveMean
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsPositiveRayCodimTwo hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (hmean : 0 < mean hp
      (affineValue V (lineSimplexPoint hp V w
        (lowerParameter hp V hregular w)
        (lowerParameter_feasible hp V hregular w))))
    (j : Fin (p + 1))
    (hj : j ≠ lowerEndpointIndex hp V hregular w) :
    0 < lineCoordinate hp V w (lowerParameter hp V hregular w) j := by
  have hnonneg := lowerParameter_feasible hp V hregular w j
  have hnezero :
      lineCoordinate hp V w (lowerParameter hp V hregular w) j ≠ 0 := by
    intro hzero
    exact hj (lowerEndpoint_unique_zero_of_positiveMean hp V hregular hcodim
      w hw hmean j hzero)
  exact lt_of_le_of_ne hnonneg (Ne.symm hnezero)
theorem upperEndpoint_coordinate_pos_of_ne_of_positiveMean
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsPositiveRayCodimTwo hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (hmean : 0 < mean hp
      (affineValue V (lineSimplexPoint hp V w
        (upperParameter hp V hregular w)
        (upperParameter_feasible hp V hregular w))))
    (j : Fin (p + 1))
    (hj : j ≠ upperEndpointIndex hp V hregular w) :
    0 < lineCoordinate hp V w (upperParameter hp V hregular w) j := by
  have hnonneg := upperParameter_feasible hp V hregular w j
  have hnezero :
      lineCoordinate hp V w (upperParameter hp V hregular w) j ≠ 0 := by
    intro hzero
    exact hj (upperEndpoint_unique_zero_of_positiveMean hp V hregular hcodim
      w hw hmean j hzero)
  exact lt_of_le_of_ne hnonneg (Ne.symm hnezero)
theorem lowerEndpoint_coordinate_pos_of_ne
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (j : Fin (p + 1))
    (hj : j ≠ lowerEndpointIndex hp V hregular w) :
    0 < lineCoordinate hp V w (lowerParameter hp V hregular w) j := by
  have hnonneg := lowerParameter_feasible hp V hregular w j
  have hnezero :
      lineCoordinate hp V w (lowerParameter hp V hregular w) j ≠ 0 := by
    intro hzero
    exact hj (lowerEndpoint_unique_zero hp V hregular hcodim w hw j hzero)
  exact lt_of_le_of_ne hnonneg (Ne.symm hnezero)
theorem upperEndpoint_coordinate_pos_of_ne
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (j : Fin (p + 1))
    (hj : j ≠ upperEndpointIndex hp V hregular w) :
    0 < lineCoordinate hp V w (upperParameter hp V hregular w) j := by
  have hnonneg := upperParameter_feasible hp V hregular w j
  have hnezero :
      lineCoordinate hp V w (upperParameter hp V hregular w) j ≠ 0 := by
    intro hzero
    exact hj (upperEndpoint_unique_zero hp V hregular hcodim w hw j hzero)
  exact lt_of_le_of_ne hnonneg (Ne.symm hnezero)
theorem lowerEndpointIndex_ne_upperEndpointIndex
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    lowerEndpointIndex hp V hregular w ≠ upperEndpointIndex hp V hregular w := by
  intro heq
  have hpos := lowerEndpointIndex_pos hp V hregular w
  have hneg := upperEndpointIndex_neg hp V hregular w
  rw [← heq] at hneg
  linarith
def facetIndexEquiv (hp : Nat.Prime p) : Fin ((p - 1) + 1) ≃ Fin p :=
  (augmentedRowEquiv hp).symm
@[simp] theorem facetIndexEquiv_facetCoordinateIndex
    (hp : Nat.Prime p) (i : Fin p) :
    facetIndexEquiv hp (facetCoordinateIndex i) = i := by
  apply Fin.ext
  simp [facetIndexEquiv, facetCoordinateIndex, augmentedRowEquiv]
@[simp] theorem facetCoordinateIndex_facetIndexEquiv
    (hp : Nat.Prime p) (i : Fin ((p - 1) + 1)) :
    facetCoordinateIndex (facetIndexEquiv hp i) = i := by
  apply Fin.ext
  simp [facetIndexEquiv, facetCoordinateIndex, augmentedRowEquiv]
noncomputable def facetCoordinates
    (hp : Nat.Prime p) (w : StandardSimplex p)
    (k : Fin (p + 1)) (hk : w k = 0) : StandardSimplex (p - 1) :=
  ⟨fun i => w (k.succAbove (facetIndexEquiv hp i)),
    ⟨fun i => w.nonneg _, by
      have hrest : (∑ i : Fin p, w (k.succAbove i)) = 1 := by
        have hsum := w.sum_eq_one
        rw [Fin.sum_univ_succAbove (fun j : Fin (p + 1) => w j) k] at hsum
        simpa [hk] using hsum
      calc
        ∑ i : Fin ((p - 1) + 1), w (k.succAbove (facetIndexEquiv hp i)) =
            ∑ i : Fin p, w (k.succAbove i) := by
              exact Fintype.sum_equiv (facetIndexEquiv hp) _ _ (fun _ => rfl)
        _ = 1 := hrest⟩⟩
@[simp] theorem facetCoordinates_apply
    (hp : Nat.Prime p) (w : StandardSimplex p)
    (k : Fin (p + 1)) (hk : w k = 0) (i : Fin ((p - 1) + 1)) :
    facetCoordinates hp w k hk i = w (k.succAbove (facetIndexEquiv hp i)) :=
  rfl
@[simp] theorem facetCoordinates_facetCoordinateIndex
    (hp : Nat.Prime p) (w : StandardSimplex p)
    (k : Fin (p + 1)) (hk : w k = 0) (i : Fin p) :
    facetCoordinates hp w k hk (facetCoordinateIndex i) = w (k.succAbove i) := by
  simp [facetCoordinates]
theorem facetCoordinates_isInterior
    (hp : Nat.Prime p) (w : StandardSimplex p)
    (k : Fin (p + 1)) (hk : w k = 0)
    (hpos : ∀ j : Fin (p + 1), j ≠ k → 0 < w j) :
    StandardSimplex.IsInterior (facetCoordinates hp w k hk) := by
  intro i
  rw [facetCoordinates_apply]
  exact hpos _ (Fin.succAbove_ne k _)
theorem facetAffineValue_facetCoordinates
    (hp : Nat.Prime p) (V : VertexMap p) (w : StandardSimplex p)
    (k : Fin (p + 1)) (hk : w k = 0) :
    facetAffineValue V k (facetCoordinates hp w k hk) = affineValue V w := by
  funext r
  unfold facetAffineValue affineValue
  calc
    ∑ i : Fin p,
        facetCoordinates hp w k hk (facetCoordinateIndex i) * facetValue V k i r =
        ∑ i : Fin p, w (k.succAbove i) * V.value (k.succAbove i) r := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [facetValue]
    _ = ∑ j : Fin (p + 1), w j * V.value j r := by
      rw [Fin.sum_univ_succAbove (fun j : Fin (p + 1) => w j * V.value j r) k]
      simp [hk]
noncomputable def fullSimplexOfFacet
    (hp : Nat.Prime p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1)) : StandardSimplex p :=
  ⟨k.insertNth (0 : Real) (fun i : Fin p => u (facetCoordinateIndex i)),
    ⟨by
      intro j
      rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
      · simp
      · simpa using u.nonneg (facetCoordinateIndex i),
     by
      rw [Fin.sum_univ_succAbove
        (fun j : Fin (p + 1) =>
          k.insertNth (0 : Real) (fun i : Fin p => u (facetCoordinateIndex i)) j) k]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add]
      calc
        ∑ i : Fin p, u (facetCoordinateIndex i) =
            ∑ i : Fin ((p - 1) + 1), u i := by
          symm
          exact Fintype.sum_equiv (facetIndexEquiv hp)
            (fun i : Fin ((p - 1) + 1) => u i)
            (fun i : Fin p => u (facetCoordinateIndex i))
            (fun i => by simp)
        _ = 1 := u.sum_eq_one⟩⟩
@[simp] theorem fullSimplexOfFacet_omitted_eq_zero
    (hp : Nat.Prime p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1)) :
    fullSimplexOfFacet hp k u k = 0 := by
  simp [fullSimplexOfFacet]
@[simp] theorem fullSimplexOfFacet_succAbove
    (hp : Nat.Prime p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1)) (i : Fin p) :
    fullSimplexOfFacet hp k u (k.succAbove i) = u (facetCoordinateIndex i) := by
  simp [fullSimplexOfFacet]
@[simp] theorem fullSimplexOfFacet_succAbove_facetIndexEquiv
    (hp : Nat.Prime p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1)) (i : Fin ((p - 1) + 1)) :
    fullSimplexOfFacet hp k u (k.succAbove (facetIndexEquiv hp i)) = u i := by
  simp [fullSimplexOfFacet]
theorem facetCoordinates_fullSimplexOfFacet
    (hp : Nat.Prime p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1)) :
    facetCoordinates hp (fullSimplexOfFacet hp k u) k
        (fullSimplexOfFacet_omitted_eq_zero hp k u) = u := by
  apply Subtype.ext
  funext i
  simp [facetCoordinates, fullSimplexOfFacet]
theorem affineValue_fullSimplexOfFacet
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1)) :
    affineValue V (fullSimplexOfFacet hp k u) = facetAffineValue V k u := by
  symm
  simpa only [facetCoordinates_fullSimplexOfFacet] using
    facetAffineValue_facetCoordinates hp V (fullSimplexOfFacet hp k u) k
      (fullSimplexOfFacet_omitted_eq_zero hp k u)
@[simp] theorem deviation_affineValue_fullSimplexOfFacet
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1)) (q : Fin (p - 1)) :
    deviation hp (affineValue V (fullSimplexOfFacet hp k u)) q =
      deviation hp (facetAffineValue V k u) q := by
  rw [affineValue_fullSimplexOfFacet]
@[simp] theorem mean_affineValue_fullSimplexOfFacet
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1)) :
    mean hp (affineValue V (fullSimplexOfFacet hp k u)) =
      mean hp (facetAffineValue V k u) := by
  rw [affineValue_fullSimplexOfFacet]
theorem fullSimplexOfFacet_deviation_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1))
    (hu : ∀ q : Fin (p - 1), deviation hp (facetAffineValue V k u) q = 0) :
    ∀ q : Fin (p - 1),
      deviation hp (affineValue V (fullSimplexOfFacet hp k u)) q = 0 := by
  intro q
  simpa using hu q
theorem fullSimplexOfFacet_mean_pos
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1))
    (hu : 0 < mean hp (facetAffineValue V k u)) :
    0 < mean hp (affineValue V (fullSimplexOfFacet hp k u)) := by
  simpa using hu
noncomputable def lowerEndpointSimplexPoint
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) : StandardSimplex p :=
  lineSimplexPoint hp V w (lowerParameter hp V hregular w)
    (lowerParameter_feasible hp V hregular w)
noncomputable def upperEndpointSimplexPoint
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) : StandardSimplex p :=
  lineSimplexPoint hp V w (upperParameter hp V hregular w)
    (upperParameter_feasible hp V hregular w)
@[simp] theorem lowerEndpointSimplexPoint_apply
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) (j : Fin (p + 1)) :
    lowerEndpointSimplexPoint hp V hregular w j =
      lineCoordinate hp V w (lowerParameter hp V hregular w) j :=
  rfl
@[simp] theorem upperEndpointSimplexPoint_apply
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) (j : Fin (p + 1)) :
    upperEndpointSimplexPoint hp V hregular w j =
      lineCoordinate hp V w (upperParameter hp V hregular w) j :=
  rfl
theorem lowerEndpointSimplexPoint_omitted_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    lowerEndpointSimplexPoint hp V hregular w
        (lowerEndpointIndex hp V hregular w) = 0 := by
  exact lowerEndpoint_coordinate_eq_zero hp V hregular w
theorem upperEndpointSimplexPoint_omitted_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    upperEndpointSimplexPoint hp V hregular w
        (upperEndpointIndex hp V hregular w) = 0 := by
  exact upperEndpoint_coordinate_eq_zero hp V hregular w
noncomputable def lowerEndpointFacetPoint
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    StandardSimplex (p - 1) :=
  facetCoordinates hp (lowerEndpointSimplexPoint hp V hregular w)
    (lowerEndpointIndex hp V hregular w)
    (lowerEndpointSimplexPoint_omitted_eq_zero hp V hregular w)
noncomputable def upperEndpointFacetPoint
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    StandardSimplex (p - 1) :=
  facetCoordinates hp (upperEndpointSimplexPoint hp V hregular w)
    (upperEndpointIndex hp V hregular w)
    (upperEndpointSimplexPoint_omitted_eq_zero hp V hregular w)
theorem lowerEndpointFacetPoint_isInterior
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0) :
    StandardSimplex.IsInterior (lowerEndpointFacetPoint hp V hregular w) := by
  refine facetCoordinates_isInterior hp
    (lowerEndpointSimplexPoint hp V hregular w)
    (lowerEndpointIndex hp V hregular w)
    (lowerEndpointSimplexPoint_omitted_eq_zero hp V hregular w) ?_
  intro j hj
  simpa [lowerEndpointSimplexPoint] using
    lowerEndpoint_coordinate_pos_of_ne hp V hregular hcodim w hw j hj
theorem upperEndpointFacetPoint_isInterior
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0) :
    StandardSimplex.IsInterior (upperEndpointFacetPoint hp V hregular w) := by
  refine facetCoordinates_isInterior hp
    (upperEndpointSimplexPoint hp V hregular w)
    (upperEndpointIndex hp V hregular w)
    (upperEndpointSimplexPoint_omitted_eq_zero hp V hregular w) ?_
  intro j hj
  simpa [upperEndpointSimplexPoint] using
    upperEndpoint_coordinate_pos_of_ne hp V hregular hcodim w hw j hj
theorem lowerEndpointFacetPoint_isInterior_of_positiveMean
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsPositiveRayCodimTwo hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (hmean : 0 < mean hp (affineValue V
      (lowerEndpointSimplexPoint hp V hregular w))) :
    StandardSimplex.IsInterior (lowerEndpointFacetPoint hp V hregular w) := by
  refine facetCoordinates_isInterior hp
    (lowerEndpointSimplexPoint hp V hregular w)
    (lowerEndpointIndex hp V hregular w)
    (lowerEndpointSimplexPoint_omitted_eq_zero hp V hregular w) ?_
  intro j hj
  simpa [lowerEndpointSimplexPoint] using
    lowerEndpoint_coordinate_pos_of_ne_of_positiveMean hp V hregular hcodim
      w hw (by simpa [lowerEndpointSimplexPoint] using hmean) j hj
theorem upperEndpointFacetPoint_isInterior_of_positiveMean
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsPositiveRayCodimTwo hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (hmean : 0 < mean hp (affineValue V
      (upperEndpointSimplexPoint hp V hregular w))) :
    StandardSimplex.IsInterior (upperEndpointFacetPoint hp V hregular w) := by
  refine facetCoordinates_isInterior hp
    (upperEndpointSimplexPoint hp V hregular w)
    (upperEndpointIndex hp V hregular w)
    (upperEndpointSimplexPoint_omitted_eq_zero hp V hregular w) ?_
  intro j hj
  simpa [upperEndpointSimplexPoint] using
    upperEndpoint_coordinate_pos_of_ne_of_positiveMean hp V hregular hcodim
      w hw (by simpa [upperEndpointSimplexPoint] using hmean) j hj
theorem lowerEndpoint_facetAffineValue_eq
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    facetAffineValue V (lowerEndpointIndex hp V hregular w)
        (lowerEndpointFacetPoint hp V hregular w) =
      affineValue V (lowerEndpointSimplexPoint hp V hregular w) := by
  simpa [lowerEndpointFacetPoint] using
    facetAffineValue_facetCoordinates hp V
      (lowerEndpointSimplexPoint hp V hregular w)
      (lowerEndpointIndex hp V hregular w)
      (lowerEndpointSimplexPoint_omitted_eq_zero hp V hregular w)
theorem upperEndpoint_facetAffineValue_eq
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    facetAffineValue V (upperEndpointIndex hp V hregular w)
        (upperEndpointFacetPoint hp V hregular w) =
      affineValue V (upperEndpointSimplexPoint hp V hregular w) := by
  simpa [upperEndpointFacetPoint] using
    facetAffineValue_facetCoordinates hp V
      (upperEndpointSimplexPoint hp V hregular w)
      (upperEndpointIndex hp V hregular w)
      (upperEndpointSimplexPoint_omitted_eq_zero hp V hregular w)
theorem lowerEndpointFacetPoint_deviation_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (q : Fin (p - 1)) :
    deviation hp
        (facetAffineValue V (lowerEndpointIndex hp V hregular w)
          (lowerEndpointFacetPoint hp V hregular w)) q = 0 := by
  rw [lowerEndpoint_facetAffineValue_eq]
  simpa [lowerEndpointSimplexPoint] using
    lineSimplexPoint_deviation_eq_zero hp V w hw
      (lowerParameter hp V hregular w)
      (lowerParameter_feasible hp V hregular w) q
theorem upperEndpointFacetPoint_deviation_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (q : Fin (p - 1)) :
    deviation hp
        (facetAffineValue V (upperEndpointIndex hp V hregular w)
          (upperEndpointFacetPoint hp V hregular w)) q = 0 := by
  rw [upperEndpoint_facetAffineValue_eq]
  simpa [upperEndpointSimplexPoint] using
    lineSimplexPoint_deviation_eq_zero hp V w hw
      (upperParameter hp V hregular w)
      (upperParameter_feasible hp V hregular w) q
theorem lowerEndpoint_mean_pos_iff_upperEndpoint_mean_pos
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (havoid : AvoidsOrigin V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0) :
    0 < mean hp (affineValue V (lowerEndpointSimplexPoint hp V hregular w)) ↔
      0 < mean hp (affineValue V (upperEndpointSimplexPoint hp V hregular w)) := by
  simpa [lowerEndpointSimplexPoint, upperEndpointSimplexPoint] using
    lineSimplexPoint_mean_pos_iff hp V hregular havoid w hw
      (lowerParameter hp V hregular w) (upperParameter hp V hregular w)
      (lowerParameter_feasible hp V hregular w)
      (upperParameter_feasible hp V hregular w)
theorem lowerEndpoint_facetHasPositiveRayIntersection
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (hmean : 0 < mean hp
      (affineValue V (lineSimplexPoint hp V w
        (lowerParameter hp V hregular w)
        (lowerParameter_feasible hp V hregular w)))) :
    FacetHasPositiveRayIntersection hp V (lowerEndpointIndex hp V hregular w) := by
  refine ⟨lowerEndpointFacetPoint hp V hregular w,
    lowerEndpointFacetPoint_isInterior hp V hregular hcodim w hw, ?_, ?_⟩
  · intro q
    exact lowerEndpointFacetPoint_deviation_eq_zero hp V hregular w hw q
  · rw [lowerEndpoint_facetAffineValue_eq]
    exact hmean
theorem upperEndpoint_facetHasPositiveRayIntersection
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (hmean : 0 < mean hp
      (affineValue V (lineSimplexPoint hp V w
        (upperParameter hp V hregular w)
        (upperParameter_feasible hp V hregular w)))) :
    FacetHasPositiveRayIntersection hp V (upperEndpointIndex hp V hregular w) := by
  refine ⟨upperEndpointFacetPoint hp V hregular w,
    upperEndpointFacetPoint_isInterior hp V hregular hcodim w hw, ?_, ?_⟩
  · intro q
    exact upperEndpointFacetPoint_deviation_eq_zero hp V hregular w hw q
  · rw [upperEndpoint_facetAffineValue_eq]
    exact hmean
theorem lowerEndpoint_facetHasPositiveRayIntersection_of_positiveCodimTwo
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsPositiveRayCodimTwo hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (hmean : 0 < mean hp
      (affineValue V (lowerEndpointSimplexPoint hp V hregular w))) :
    FacetHasPositiveRayIntersection hp V (lowerEndpointIndex hp V hregular w) := by
  refine ⟨lowerEndpointFacetPoint hp V hregular w,
    lowerEndpointFacetPoint_isInterior_of_positiveMean hp V hregular hcodim
      w hw hmean, ?_, ?_⟩
  · intro q
    exact lowerEndpointFacetPoint_deviation_eq_zero hp V hregular w hw q
  · rw [lowerEndpoint_facetAffineValue_eq]
    exact hmean
theorem upperEndpoint_facetHasPositiveRayIntersection_of_positiveCodimTwo
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsPositiveRayCodimTwo hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0)
    (hmean : 0 < mean hp
      (affineValue V (upperEndpointSimplexPoint hp V hregular w))) :
    FacetHasPositiveRayIntersection hp V (upperEndpointIndex hp V hregular w) := by
  refine ⟨upperEndpointFacetPoint hp V hregular w,
    upperEndpointFacetPoint_isInterior_of_positiveMean hp V hregular hcodim
      w hw hmean, ?_, ?_⟩
  · intro q
    exact upperEndpointFacetPoint_deviation_eq_zero hp V hregular w hw q
  · rw [upperEndpoint_facetAffineValue_eq]
    exact hmean
theorem lineParameter_eq_lower_or_upper_of_coordinate_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p)
    (t : Real) (ht : LineFeasible hp V w t) (k : Fin (p + 1))
    (hk : lineCoordinate hp V w t k = 0) :
    t = lowerParameter hp V hregular w ∨
      t = upperParameter hp V hregular w := by
  have htIcc := (lineFeasible_iff_mem_Icc hp V hregular w t).1 ht
  rcases lt_trichotomy (cofactorDirection hp V k) 0 with hcneg | hczero | hcpos
  · have hcne : cofactorDirection hp V k ≠ 0 := ne_of_lt hcneg
    have hmul : t * cofactorDirection hp V k = -w k := by
      unfold lineCoordinate at hk
      linarith
    have hthreshold : t = -w k / cofactorDirection hp V k := by
      exact (eq_div_iff hcne).2 hmul
    right
    apply le_antisymm htIcc.2
    rw [hthreshold]
    exact upperParameter_le_negative_threshold hp V hregular w k hcneg
  · exact False.elim (cofactorDirection_ne_zero hp V hregular k hczero)
  · have hcne : cofactorDirection hp V k ≠ 0 := ne_of_gt hcpos
    have hmul : t * cofactorDirection hp V k = -w k := by
      unfold lineCoordinate at hk
      linarith
    have hthreshold : t = -w k / cofactorDirection hp V k := by
      exact (eq_div_iff hcne).2 hmul
    left
    apply le_antisymm
    · rw [hthreshold]
      exact positive_threshold_le_lowerParameter hp V hregular w k hcpos
    · exact htIcc.1
theorem facetHasPositiveRayIntersection_endpoint_classification
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w₀ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0)
    (k : Fin (p + 1))
    (hfacet : FacetHasPositiveRayIntersection hp V k) :
    (k = lowerEndpointIndex hp V hregular w₀ ∧
        0 < mean hp
          (affineValue V (lowerEndpointSimplexPoint hp V hregular w₀))) ∨
      (k = upperEndpointIndex hp V hregular w₀ ∧
        0 < mean hp
          (affineValue V (upperEndpointSimplexPoint hp V hregular w₀))) := by
  rcases hfacet with ⟨u, hu, hdev, hmean⟩
  let w₁ : StandardSimplex p := fullSimplexOfFacet hp k u
  have hw₁ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₁) q = 0 := by
    intro q
    simpa [w₁] using fullSimplexOfFacet_deviation_eq_zero hp V k u hdev q
  have hw₁mean : 0 < mean hp (affineValue V w₁) := by
    simpa [w₁] using fullSimplexOfFacet_mean_pos hp V k u hmean
  obtain ⟨t, ht, hpoint⟩ :=
    exists_lineSimplexPoint_eq_of_deviation_eq_zero
      hp V hregular w₀ w₁ hw₀ hw₁
  have hkzero : lineCoordinate hp V w₀ t k = 0 := by
    have hcoord : w₁ k = lineCoordinate hp V w₀ t k := by
      simpa [lineSimplexPoint_apply] using
        congrArg (fun z : StandardSimplex p => z k) hpoint
    have hw₁zero : w₁ k = 0 := by
      simpa [w₁] using fullSimplexOfFacet_omitted_eq_zero hp k u
    linarith
  rcases lineParameter_eq_lower_or_upper_of_coordinate_eq_zero
      hp V hregular w₀ t ht k hkzero with htLower | htUpper
  · subst t
    have hkLower : k = lowerEndpointIndex hp V hregular w₀ :=
      lowerEndpoint_unique_zero hp V hregular hcodim w₀ hw₀ k hkzero
    left
    refine ⟨hkLower, ?_⟩
    rw [hpoint] at hw₁mean
    simpa [lowerEndpointSimplexPoint] using hw₁mean
  · subst t
    have hkUpper : k = upperEndpointIndex hp V hregular w₀ :=
      upperEndpoint_unique_zero hp V hregular hcodim w₀ hw₀ k hkzero
    right
    refine ⟨hkUpper, ?_⟩
    rw [hpoint] at hw₁mean
    simpa [upperEndpointSimplexPoint] using hw₁mean
theorem facetHasPositiveRayIntersection_endpoint_classification_of_positiveCodimTwo
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsPositiveRayCodimTwo hp V)
    (w₀ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0)
    (k : Fin (p + 1))
    (hfacet : FacetHasPositiveRayIntersection hp V k) :
    (k = lowerEndpointIndex hp V hregular w₀ ∧
        0 < mean hp
          (affineValue V (lowerEndpointSimplexPoint hp V hregular w₀))) ∨
      (k = upperEndpointIndex hp V hregular w₀ ∧
        0 < mean hp
          (affineValue V (upperEndpointSimplexPoint hp V hregular w₀))) := by
  rcases hfacet with ⟨u, hu, hdev, hmean⟩
  let w₁ : StandardSimplex p := fullSimplexOfFacet hp k u
  have hw₁ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₁) q = 0 := by
    intro q
    simpa [w₁] using fullSimplexOfFacet_deviation_eq_zero hp V k u hdev q
  have hw₁mean : 0 < mean hp (affineValue V w₁) := by
    simpa [w₁] using fullSimplexOfFacet_mean_pos hp V k u hmean
  obtain ⟨t, ht, hpoint⟩ :=
    exists_lineSimplexPoint_eq_of_deviation_eq_zero
      hp V hregular w₀ w₁ hw₀ hw₁
  have hkzero : lineCoordinate hp V w₀ t k = 0 := by
    have hcoord : w₁ k = lineCoordinate hp V w₀ t k := by
      simpa [lineSimplexPoint_apply] using
        congrArg (fun z : StandardSimplex p => z k) hpoint
    have hw₁zero : w₁ k = 0 := by
      simpa [w₁] using fullSimplexOfFacet_omitted_eq_zero hp k u
    linarith
  rcases lineParameter_eq_lower_or_upper_of_coordinate_eq_zero
      hp V hregular w₀ t ht k hkzero with htLower | htUpper
  · subst t
    have hmeanLower : 0 < mean hp
        (affineValue V (lowerEndpointSimplexPoint hp V hregular w₀)) := by
      rw [hpoint] at hw₁mean
      simpa [lowerEndpointSimplexPoint] using hw₁mean
    have hkLower : k = lowerEndpointIndex hp V hregular w₀ :=
      lowerEndpoint_unique_zero_of_positiveMean hp V hregular hcodim w₀ hw₀
        (by simpa [lowerEndpointSimplexPoint] using hmeanLower) k hkzero
    exact Or.inl ⟨hkLower, hmeanLower⟩
  · subst t
    have hmeanUpper : 0 < mean hp
        (affineValue V (upperEndpointSimplexPoint hp V hregular w₀)) := by
      rw [hpoint] at hw₁mean
      simpa [upperEndpointSimplexPoint] using hw₁mean
    have hkUpper : k = upperEndpointIndex hp V hregular w₀ :=
      upperEndpoint_unique_zero_of_positiveMean hp V hregular hcodim w₀ hw₀
        (by simpa [upperEndpointSimplexPoint] using hmeanUpper) k hkzero
    exact Or.inr ⟨hkUpper, hmeanUpper⟩
theorem facetHasPositiveRayIntersection_imp_eq_lower_or_upper_of_positiveCodimTwo
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsPositiveRayCodimTwo hp V)
    (w₀ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0)
    (k : Fin (p + 1)) :
    FacetHasPositiveRayIntersection hp V k →
      k = lowerEndpointIndex hp V hregular w₀ ∨
        k = upperEndpointIndex hp V hregular w₀ := by
  intro hfacet
  rcases facetHasPositiveRayIntersection_endpoint_classification_of_positiveCodimTwo
      hp V hregular hcodim w₀ hw₀ k hfacet with hLower | hUpper
  · exact Or.inl hLower.1
  · exact Or.inr hUpper.1
theorem facetHasPositiveRayIntersection_iff_eq_lower_or_upper_of_positiveCodimTwo
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsPositiveRayCodimTwo hp V)
    (havoid : AvoidsOrigin V)
    (w₀ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0)
    (hlowerMean : 0 < mean hp
      (affineValue V (lowerEndpointSimplexPoint hp V hregular w₀)))
    (k : Fin (p + 1)) :
    FacetHasPositiveRayIntersection hp V k ↔
      k = lowerEndpointIndex hp V hregular w₀ ∨
        k = upperEndpointIndex hp V hregular w₀ := by
  constructor
  · exact facetHasPositiveRayIntersection_imp_eq_lower_or_upper_of_positiveCodimTwo
      hp V hregular hcodim w₀ hw₀ k
  · rintro (rfl | rfl)
    · exact lowerEndpoint_facetHasPositiveRayIntersection_of_positiveCodimTwo
        hp V hregular hcodim w₀ hw₀ hlowerMean
    · have hupperMean : 0 < mean hp
          (affineValue V (upperEndpointSimplexPoint hp V hregular w₀)) :=
        (lowerEndpoint_mean_pos_iff_upperEndpoint_mean_pos
          hp V hregular havoid w₀ hw₀).1 hlowerMean
      exact upperEndpoint_facetHasPositiveRayIntersection_of_positiveCodimTwo
        hp V hregular hcodim w₀ hw₀ hupperMean
theorem facetHasPositiveRayIntersection_imp_eq_lower_or_upper
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w₀ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0)
    (k : Fin (p + 1)) :
    FacetHasPositiveRayIntersection hp V k →
      k = lowerEndpointIndex hp V hregular w₀ ∨
        k = upperEndpointIndex hp V hregular w₀ := by
  intro hfacet
  rcases facetHasPositiveRayIntersection_endpoint_classification
      hp V hregular hcodim w₀ hw₀ k hfacet with hLower | hUpper
  · exact Or.inl hLower.1
  · exact Or.inr hUpper.1
theorem facetHasPositiveRayIntersection_iff_eq_lower_or_upper
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (havoid : AvoidsOrigin V)
    (w₀ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0)
    (hlowerMean : 0 < mean hp
      (affineValue V (lowerEndpointSimplexPoint hp V hregular w₀)))
    (k : Fin (p + 1)) :
    FacetHasPositiveRayIntersection hp V k ↔
      k = lowerEndpointIndex hp V hregular w₀ ∨
        k = upperEndpointIndex hp V hregular w₀ := by
  constructor
  · exact facetHasPositiveRayIntersection_imp_eq_lower_or_upper
      hp V hregular hcodim w₀ hw₀ k
  · rintro (rfl | rfl)
    · exact lowerEndpoint_facetHasPositiveRayIntersection
        hp V hregular hcodim w₀ hw₀ hlowerMean
    · have hupperMean : 0 < mean hp
          (affineValue V (upperEndpointSimplexPoint hp V hregular w₀)) :=
        (lowerEndpoint_mean_pos_iff_upperEndpoint_mean_pos
          hp V hregular havoid w₀ hw₀).1 hlowerMean
      exact upperEndpoint_facetHasPositiveRayIntersection
        hp V hregular hcodim w₀ hw₀ hupperMean
inductive RayBoundaryCertificate
    (hp : Nat.Prime p) (V : VertexMap p) : Type
  | empty
      (no_positive_facet : ∀ k, ¬ FacetHasPositiveRayIntersection hp V k)
  | pair
      (lower upper : Fin (p + 1))
      (lower_ne_upper : lower ≠ upper)
      (lower_positive : 0 < cofactorDirection hp V lower)
      (upper_negative : cofactorDirection hp V upper < 0)
      (positive_facets : ∀ k,
        FacetHasPositiveRayIntersection hp V k ↔ k = lower ∨ k = upper)
def RayBoundaryTheorem : Prop :=
  ∀ {p : Nat} (hp : Nat.Prime p) (V : VertexMap p),
    GeneralPosition hp V → Nonempty (RayBoundaryCertificate hp V)
noncomputable def rayBoundaryCertificate
    (hp : Nat.Prime p) (V : VertexMap p)
    (hgp : GeneralPosition hp V) : RayBoundaryCertificate hp V := by
  classical
  by_cases hzero : ∃ w : StandardSimplex p,
      ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0
  · let w₀ : StandardSimplex p := Classical.choose hzero
    have hw₀ : ∀ q : Fin (p - 1),
        deviation hp (affineValue V w₀) q = 0 := Classical.choose_spec hzero
    by_cases hlowerMean : 0 < mean hp
        (affineValue V (lowerEndpointSimplexPoint hp V hgp.facetRegular w₀))
    · exact RayBoundaryCertificate.pair
        (lowerEndpointIndex hp V hgp.facetRegular w₀)
        (upperEndpointIndex hp V hgp.facetRegular w₀)
        (lowerEndpointIndex_ne_upperEndpointIndex hp V hgp.facetRegular w₀)
        (lowerEndpointIndex_pos hp V hgp.facetRegular w₀)
        (upperEndpointIndex_neg hp V hgp.facetRegular w₀)
        (facetHasPositiveRayIntersection_iff_eq_lower_or_upper
          hp V hgp.facetRegular hgp.avoidsCodimTwo hgp.avoidsOrigin
          w₀ hw₀ hlowerMean)
    · exact RayBoundaryCertificate.empty (fun k hfacet => by
        rcases facetHasPositiveRayIntersection_endpoint_classification
            hp V hgp.facetRegular hgp.avoidsCodimTwo w₀ hw₀ k hfacet with
          hLower | hUpper
        · exact hlowerMean hLower.2
        · have hlowerMean' : 0 < mean hp
              (affineValue V
                (lowerEndpointSimplexPoint hp V hgp.facetRegular w₀)) :=
            (lowerEndpoint_mean_pos_iff_upperEndpoint_mean_pos
              hp V hgp.facetRegular hgp.avoidsOrigin w₀ hw₀).2 hUpper.2
          exact hlowerMean hlowerMean')
  · exact RayBoundaryCertificate.empty (fun k hfacet => by
      rcases hfacet with ⟨u, huInterior, huDeviation, huMean⟩
      apply hzero
      exact ⟨fullSimplexOfFacet hp k u,
        fullSimplexOfFacet_deviation_eq_zero hp V k u huDeviation⟩)
noncomputable def rayBoundaryCertificate_of_positiveRayGeneralPosition
    (hp : Nat.Prime p) (V : VertexMap p)
    (hgp : PositiveRayGeneralPosition hp V) : RayBoundaryCertificate hp V := by
  classical
  by_cases hzero : ∃ w : StandardSimplex p,
      ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0
  · let w₀ : StandardSimplex p := Classical.choose hzero
    have hw₀ : ∀ q : Fin (p - 1),
        deviation hp (affineValue V w₀) q = 0 := Classical.choose_spec hzero
    by_cases hlowerMean : 0 < mean hp
        (affineValue V (lowerEndpointSimplexPoint hp V hgp.facetRegular w₀))
    · exact RayBoundaryCertificate.pair
        (lowerEndpointIndex hp V hgp.facetRegular w₀)
        (upperEndpointIndex hp V hgp.facetRegular w₀)
        (lowerEndpointIndex_ne_upperEndpointIndex hp V hgp.facetRegular w₀)
        (lowerEndpointIndex_pos hp V hgp.facetRegular w₀)
        (upperEndpointIndex_neg hp V hgp.facetRegular w₀)
        (facetHasPositiveRayIntersection_iff_eq_lower_or_upper_of_positiveCodimTwo
          hp V hgp.facetRegular hgp.avoidsPositiveRayCodimTwo hgp.avoidsOrigin
          w₀ hw₀ hlowerMean)
    · exact RayBoundaryCertificate.empty (fun k hfacet => by
        rcases
            facetHasPositiveRayIntersection_endpoint_classification_of_positiveCodimTwo
              hp V hgp.facetRegular hgp.avoidsPositiveRayCodimTwo
              w₀ hw₀ k hfacet with
          hLower | hUpper
        · exact hlowerMean hLower.2
        · have hlowerMean' : 0 < mean hp
              (affineValue V
                (lowerEndpointSimplexPoint hp V hgp.facetRegular w₀)) :=
            (lowerEndpoint_mean_pos_iff_upperEndpoint_mean_pos
              hp V hgp.facetRegular hgp.avoidsOrigin w₀ hw₀).2 hUpper.2
          exact hlowerMean hlowerMean')
  · exact RayBoundaryCertificate.empty (fun k hfacet => by
      rcases hfacet with ⟨u, huInterior, huDeviation, huMean⟩
      apply hzero
      exact ⟨fullSimplexOfFacet hp k u,
        fullSimplexOfFacet_deviation_eq_zero hp V k u huDeviation⟩)
end VertexMap
end AffinePositiveRayBoundary
end NRR


