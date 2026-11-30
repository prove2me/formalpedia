-- Prove2me | Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:02:41.8592+00:00
-- url     : https://prove2.me/theorems/66516d50-5f03-5558-a734-92d42b601705
-- title:
--   Reference Affine Orbit Count
-- statement:
--   Definitions and structural lemmas for Reference Affine Orbit Count, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean

import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Order.Support
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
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
import Theorems.hex_8d.hex_d6.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_transport_chain_apply
import Theorems.hex_48.hex_fc.Thm_NRR_FoxNeuwirthOrderComplex_Realization_nonneg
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
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp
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
import Theorems.hex_51.hex_ff.Thm_SphereOddDegree_RP_exists_rep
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
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
namespace NRR
open scoped BigOperators Matrix
variable {p : Nat}
namespace FoxNeuwirthOrderComplex
namespace ReferenceAffineOrbitCount
open MaximalFlagCode TopFlagSubdivision PrimeOrbitCycle
@[simp] theorem stageIndex_val (hp : Nat.Prime p) (i : Fin (p - 1 + 1)) :
    (stageIndex hp i).1 = i.1 := rfl
def lastLabel (hp : Nat.Prime p) : Fin p :=
  ⟨p - 1, by have := hp.pos; omega⟩
def coordinateLabel (hp : Nat.Prime p) (r : Fin (p - 1)) : Fin p :=
  ⟨r.1, by have := hp.two_le; omega⟩
def triangular (n : Nat) : Nat := n * (n + 1) / 2
theorem triangular_two_mul (n : Nat) : 2 * triangular n = n * (n + 1) := by
  unfold triangular
  rw [Nat.mul_div_cancel']
  exact (Nat.even_mul_succ_self n).two_dvd
@[simp] theorem triangular_succ_sub (n : Nat) :
    (triangular (n + 1) : Int) - triangular n = n + 1 := by
  have h1 := triangular_two_mul n
  have h2 := triangular_two_mul (n + 1)
  have e : triangular (n + 1) = triangular n + (n + 1) := by nlinarith [h1, h2]
  rw [e]; push_cast; ring
theorem triangular_strictMono : StrictMono triangular := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := triangular_succ_sub n
  omega
theorem triangular_injective : Function.Injective triangular :=
  triangular_strictMono.injective
theorem sum_if_one_zero_eq_card
    {X R : Type*} [Fintype X] [DecidableEq X] [Semiring R]
    (P : X → Prop) [DecidablePred P] :
    (∑ x : X, if P x then (1 : R) else 0) =
      ((Fintype.card {x : X // P x} : Nat) : R) := by
  classical
  rw [Fintype.card_subtype]
  simp
def blockDifference
    (hp : Nat.Prime p) (c : BarredPermutation p) (r : Fin (p - 1)) : Int :=
  (c.blockIndex (coordinateLabel hp r) : Int) -
    (c.blockIndex (lastLabel hp) : Int)
def topDirection
    (hp : Nat.Prime p) (c : BarredPermutation p) (r : Fin (p - 1)) : Int :=
  (triangular (c.rank (coordinateLabel hp r)).1 : Int) -
    (triangular (c.rank (lastLabel hp)).1 : Int)
def liftedVertexValue
    (hp : Nat.Prime p) (epsilon : Real)
    (c : BarredPermutation p) (x : Fin p) : Real :=
  if c.IsTop then
    -epsilon * (triangular (c.rank x).1 : Real)
  else
    (c.blockIndex x : Real)
noncomputable def mapAt
    (hp : Nat.Prime p) (epsilon : Real) : AffineVertexMap p (p - 1) where
  vertexValue c r :=
    if c.IsTop then
      -epsilon * (topDirection hp c r : Real)
    else
      (blockDifference hp c r : Real)
theorem mapAt_vertexValue_eq_lifted_sub
    (hp : Nat.Prime p) (epsilon : Real)
    (c : BarredPermutation p) (r : Fin (p - 1)) :
    (mapAt hp epsilon).vertexValue c r =
      liftedVertexValue hp epsilon c (coordinateLabel hp r) -
        liftedVertexValue hp epsilon c (lastLabel hp) := by
  by_cases htop : c.IsTop
  · simp [mapAt, liftedVertexValue, topDirection, htop]
    ring
  · simp [mapAt, liftedVertexValue, blockDifference, htop]
def selectedCode (sigma : Equiv.Perm (Fin p)) : Code p where
  bottom := sigma
  removal := 1
  top := sigma
noncomputable def selectedSimplex
    (hp : Nat.Prime p) (sigma : Equiv.Perm (Fin p)) : Simplex p (p - 1) :=
  toSimplex hp (selectedCode sigma)
def IsSelected
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) : Prop :=
  ∃ sigma : Equiv.Perm (Fin p), s = selectedSimplex hp sigma
noncomputable instance isSelectedDecidable
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) : Decidable (IsSelected hp s) :=
  Classical.dec _
@[simp] theorem selectedCode_bottom (sigma : Equiv.Perm (Fin p)) :
    (selectedCode sigma).bottom = sigma := rfl
@[simp] theorem selectedCode_removal (sigma : Equiv.Perm (Fin p)) :
    (selectedCode sigma).removal = 1 := rfl
@[simp] theorem selectedCode_top (sigma : Equiv.Perm (Fin p)) :
    (selectedCode sigma).top = sigma := rfl
theorem permSignInt_eq_one_or_neg_one
    {n : Nat} (sigma : Equiv.Perm (Fin n)) :
    permSignInt sigma = 1 ∨ permSignInt sigma = -1 := by
  unfold permSignInt
  rcases Int.units_eq_one_or (Equiv.Perm.sign sigma) with h | h
  · left
    simp [h]
  · right
    simp [h]
theorem toSimplex_isTop_iff_last
    (hp : Nat.Prime p) (z : Code p) (i : Fin (p - 1 + 1)) :
    (toSimplex hp z i).IsTop ↔ i.1 = p - 1 := by
  classical
  rw [toSimplex_apply]
  unfold BarredPermutation.IsTop stageCell
  constructor
  · intro htop
    by_contra hi
    have hi' : i.1 < p - 1 := by
      have hib := i.2
      omega
    let r : Fin (p - 1) := z.removal ⟨i.1, hi'⟩
    have hr : r ∈ retainedBars z (stageIndex hp i) := by
      rw [mem_retainedBars_iff]
      simp [r]
    have hempty : retainedBars z (stageIndex hp i) = ∅ := htop
    rw [hempty] at hr
    exact Finset.notMem_empty r hr
  · intro hi
    apply Finset.eq_empty_iff_forall_notMem.2
    intro r hr
    rw [mem_retainedBars_iff] at hr
    have hrb := (z.removal.symm r).2
    simp only [stageIndex_val, hi] at hr
    omega
def lowerCumulativeMatrix (n : Nat) : Matrix (Fin n) (Fin n) Int :=
  Matrix.of fun i j => if j.1 ≤ i.1 then 1 else 0
theorem det_lowerCumulativeMatrix (n : Nat) :
    Matrix.det (lowerCumulativeMatrix n) = 1 := by
  classical
  rw [Matrix.det_of_isLowerTriangular (lowerCumulativeMatrix n) (by
    intro i j hij
    have hlt : i < j := by simpa using hij
    have hval : i.1 < j.1 := hlt
    simp only [lowerCumulativeMatrix, Matrix.of_apply]
    rw [if_neg (by omega)])]
  simp [lowerCumulativeMatrix]
def cumulativePermutationMatrix
    {n : Nat} (rho : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) Int :=
  Matrix.of fun k j => if j.1 ≤ (rho.symm k).1 then 1 else 0
theorem det_cumulativePermutationMatrix
    {n : Nat} (rho : Equiv.Perm (Fin n)) :
    Matrix.det (cumulativePermutationMatrix rho) = permSignInt rho := by
  classical
  have hmul : cumulativePermutationMatrix rho =
      Equiv.Perm.permMatrix Int rho.symm * lowerCumulativeMatrix n := by
    ext k j
    simp only [cumulativePermutationMatrix, lowerCumulativeMatrix,
      Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq]
    rw [Finset.sum_eq_single (rho.symm k)]
    · simp
    · intro x _ hx
      rw [if_neg (fun h => hx h.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmul, Matrix.det_mul, Matrix.det_permutation,
    det_lowerCumulativeMatrix]
  simp [permSignInt]
theorem coordinateLabel_range
    (hp : Nat.Prime p) :
    Set.range (coordinateLabel hp) = {x : Fin p | x ≠ lastLabel hp} := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    simp only [coordinateLabel, lastLabel, Set.mem_ofPred_eq, ne_eq, Fin.mk.injEq]
    have := r.2; omega
  · intro hx
    refine ⟨⟨x.1, ?_⟩, Fin.ext rfl⟩
    have hxlast : x.1 ≠ p - 1 := by
      intro h
      apply hx
      apply Fin.ext
      simpa [lastLabel] using h
    have xb := x.2
    omega
theorem weighted_lifted_difference_eq_zero
    (hp : Nat.Prime p) (epsilon : Real)
    (s : Simplex p (p - 1)) (w : StandardSimplex (p - 1))
    (hzero : ∀ r, (mapAt hp epsilon).value s w r = 0)
    (x y : Fin p) :
    (∑ i : Fin (p - 1 + 1), w i *
      (liftedVertexValue hp epsilon (s i) x -
        liftedVertexValue hp epsilon (s i) y)) = 0 := by
  classical
  have hcoordinate (u : Fin p) :
      (∑ i : Fin (p - 1 + 1), w i *
        (liftedVertexValue hp epsilon (s i) u -
          liftedVertexValue hp epsilon (s i) (lastLabel hp))) = 0 := by
    by_cases hu : u = lastLabel hp
    · subst u
      simp
    · have huRange : u ∈ Set.range (coordinateLabel hp) := by
        rw [coordinateLabel_range hp]
        exact hu
      rcases huRange with ⟨r, rfl⟩
      simpa only [AffineVertexMap.value, mapAt_vertexValue_eq_lifted_sub]
        using hzero r
  calc
    (∑ i : Fin (p - 1 + 1), w i *
        (liftedVertexValue hp epsilon (s i) x -
          liftedVertexValue hp epsilon (s i) y)) =
        (∑ i : Fin (p - 1 + 1), w i *
          (liftedVertexValue hp epsilon (s i) x -
            liftedVertexValue hp epsilon (s i) (lastLabel hp))) -
        (∑ i : Fin (p - 1 + 1), w i *
          (liftedVertexValue hp epsilon (s i) y -
            liftedVertexValue hp epsilon (s i) (lastLabel hp))) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = 0 := by rw [hcoordinate x, hcoordinate y, sub_self]
theorem stageBlock_adjacent_sub
    (hp : Nat.Prime p) (z : Code p) (j : Fin p) (r : Fin (p - 1)) :
    (stageBlock z j (z.bottom.symm (stageIndex hp r.succ)) : Int) -
        stageBlock z j (z.bottom.symm (stageIndex hp r.castSucc)) =
      if j.1 ≤ (z.removal.symm r).1 then 1 else 0 := by
  classical
  let S := retainedBars z j
  have hbottomSucc : z.bottom (z.bottom.symm (stageIndex hp r.succ)) = stageIndex hp r.succ :=
    z.bottom.apply_symm_apply _
  have hbottomCast :
      z.bottom (z.bottom.symm (stageIndex hp r.castSucc)) = stageIndex hp r.castSucc :=
    z.bottom.apply_symm_apply _
  simp only [stageBlock, hbottomSucc, hbottomCast, stageIndex_succ_val,
    stageIndex_castSucc_val]
  change ((S.filter fun q => q.1 < r.1 + 1).card : Int) -
      (S.filter fun q => q.1 < r.1).card =
        if j.1 ≤ (z.removal.symm r).1 then 1 else 0
  by_cases hr : r ∈ S
  · have hfilter :
        S.filter (fun q => q.1 < r.1 + 1) =
          insert r (S.filter fun q => q.1 < r.1) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hqS, hq⟩
        by_cases hqr : q = r
        · exact Or.inl hqr
        · exact Or.inr ⟨hqS, by
            have hvalne : q.1 ≠ r.1 := fun h => hqr (Fin.ext h)
            omega⟩
      · rintro (rfl | ⟨hqS, hq⟩)
        · exact ⟨hr, by omega⟩
        · exact ⟨hqS, by omega⟩
    rw [hfilter, Finset.card_insert_of_notMem (by simp)]
    rw [if_pos ((mem_retainedBars_iff z j r).1 hr)]
    norm_num
  · have hfilter :
        S.filter (fun q => q.1 < r.1 + 1) =
          S.filter (fun q => q.1 < r.1) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hqS, hq⟩
        refine ⟨hqS, ?_⟩
        by_contra hnot
        have hval : q.1 = r.1 := by omega
        exact hr (Fin.ext hval ▸ hqS)
      · rintro ⟨hqS, hq⟩
        exact ⟨hqS, by omega⟩
    rw [hfilter, sub_self]
    rw [if_neg]
    exact fun h => hr ((mem_retainedBars_iff z j r).2 h)
theorem sum_fin_le_indicator
    {n : Nat} (r : Fin n) :
    (∑ j : Fin n, if j ≤ r then (1 : Int) else 0) =
      ((r.1 + 1 : Nat) : Int) := by
  rw [sum_if_one_zero_eq_card]
  norm_cast
  rw [Fintype.card_subtype]
  have hset :
      Finset.univ.filter (fun j : Fin n => j ≤ r) = Finset.Iic r := by
    ext j
    simp [Finset.mem_Iic]
  rw [hset, Fin.card_Iic]
theorem selected_stageBlock_sum_rank
    (hp : Nat.Prime p) (sigma : Equiv.Perm (Fin p)) (x : Fin p) :
    (∑ j : Fin (p - 1),
      (stageBlock (selectedCode sigma) (stageIndex hp j.castSucc) x : Int)) =
      (triangular (sigma x).1 : Int) := by
  classical
  have hgeneral : ∀ m : Nat, ∀ hm : m < p,
      (∑ j : Fin (p - 1),
        (stageBlock (selectedCode sigma) (stageIndex hp j.castSucc)
          (sigma.symm ⟨m, hm⟩) : Int)) =
        (triangular m : Int) := by
    intro m
    induction m with
    | zero =>
        intro hm
        simp [stageBlock, selectedCode]
        change 0 = 0
        rfl
    | succ m ih =>
        intro hm
        have hm0 : m < p := by omega
        let r : Fin (p - 1) := ⟨m, by omega⟩
        let x0 : Fin p := sigma.symm ⟨m, hm0⟩
        let x1 : Fin p := sigma.symm ⟨m + 1, hm⟩
        have hsucc : stageIndex hp r.succ = (⟨m + 1, hm⟩ : Fin p) := by
          apply Fin.ext
          simp [r]
        have hcast : stageIndex hp r.castSucc = (⟨m, hm0⟩ : Fin p) := by
          apply Fin.ext
          simp [r]
        have hdiff (j : Fin (p - 1)) :
            (stageBlock (selectedCode sigma) (stageIndex hp j.castSucc) x1 : Int) -
                stageBlock (selectedCode sigma) (stageIndex hp j.castSucc) x0 =
              if j ≤ r then 1 else 0 := by
          have h := stageBlock_adjacent_sub hp (selectedCode sigma)
            (stageIndex hp j.castSucc) r
          have e1 : (selectedCode sigma).bottom.symm (stageIndex hp r.succ) = x1 := by
            show sigma.symm (stageIndex hp r.succ) = sigma.symm ⟨m + 1, hm⟩
            rw [hsucc]
          have e0 : (selectedCode sigma).bottom.symm (stageIndex hp r.castSucc) = x0 := by
            show sigma.symm (stageIndex hp r.castSucc) = sigma.symm ⟨m, hm0⟩
            rw [hcast]
          rw [e1, e0] at h
          rw [h]
          have hval : ((selectedCode sigma).removal.symm r).1 = r.1 := by
            change ((1 : Equiv.Perm (Fin (p - 1))).symm r).1 = r.1
            rfl
          simp only [hval, stageIndex_val, Fin.le_def, Fin.val_castSucc]
        have hsumdiff :
            (∑ j : Fin (p - 1),
                (stageBlock (selectedCode sigma) (stageIndex hp j.castSucc) x1 : Int)) -
              (∑ j : Fin (p - 1),
                (stageBlock (selectedCode sigma) (stageIndex hp j.castSucc) x0 : Int)) =
              ∑ j : Fin (p - 1), if j ≤ r then (1 : Int) else 0 := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          exact hdiff j
        have hcount :
            (∑ j : Fin (p - 1), if j ≤ r then (1 : Int) else 0) =
              ((m + 1 : Nat) : Int) := by
          simpa [r] using sum_fin_le_indicator r
        calc
          (∑ j : Fin (p - 1),
              (stageBlock (selectedCode sigma) (stageIndex hp j.castSucc)
                (sigma.symm ⟨m + 1, hm⟩) : Int)) =
              (∑ j : Fin (p - 1),
                (stageBlock (selectedCode sigma) (stageIndex hp j.castSucc)
                  (sigma.symm ⟨m, hm0⟩) : Int)) + ((m + 1 : Nat) : Int) := by
                simpa [x0, x1, add_comm] using
                  sub_eq_iff_eq_add.mp (hsumdiff.trans hcount)
          _ = (triangular m : Int) + ((m + 1 : Nat) : Int) := by
                rw [ih hm0]
          _ = (triangular (m + 1) : Int) := by
                have htri := triangular_succ_sub m
                omega
  simpa using hgeneral (sigma x).1 (sigma x).2
theorem sum_blockDifference_selected
    (hp : Nat.Prime p) (sigma : Equiv.Perm (Fin p)) (r : Fin (p - 1)) :
    (∑ j : Fin (p - 1),
      blockDifference hp (selectedSimplex hp sigma j.castSucc) r) =
      topDirection hp (selectedSimplex hp sigma (Fin.last (p - 1))) r := by
  simp only [blockDifference, selectedSimplex, toSimplex_apply,
    stageCell_blockIndex]
  rw [Finset.sum_sub_distrib,
    selected_stageBlock_sum_rank hp sigma (coordinateLabel hp r),
    selected_stageBlock_sum_rank hp sigma (lastLabel hp)]
  simp [topDirection, selectedSimplex, toSimplex_apply, stageIndex_last,
    stageCell, stageRank_last hp]
def cutBasisMatrix
    (hp : Nat.Prime p) (sigma : Equiv.Perm (Fin p)) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) Int :=
  Matrix.of fun r k =>
    (if (sigma (coordinateLabel hp r)).1 > k.1 then 1 else 0) -
      (if (sigma (lastLabel hp)).1 > k.1 then 1 else 0)
theorem det_cutBasisMatrix
    (hp : Nat.Prime p) (sigma : Equiv.Perm (Fin p)) :
    Matrix.det (cutBasisMatrix hp sigma) =
      (-1 : Int) ^ (p - 1) * permSignInt sigma := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let A : Matrix (Fin p) (Fin p) Int := Matrix.of fun x j =>
    if j.1 ≤ (sigma x).1 then 1 else 0
  let T : Matrix (Fin p) (Fin p) Int := Matrix.of fun i j =>
    if i = lastLabel hp then
      if j = lastLabel hp then 1 else 0
    else if j = i then 1 else if j = lastLabel hp then -1 else 0
  let B : Matrix (Fin p) (Fin p) Int := T * A
  have hTtri : T.BlockTriangular id := by
    intro i j hji
    have hji2 : j.1 < i.1 := hji
    have hjlast : j ≠ lastLabel hp := by
      intro h; subst h
      have hll : (lastLabel hp).1 = p - 1 := rfl
      have hi2 : i.1 < p := i.2
      omega
    simp only [T, Matrix.of_apply]
    by_cases hi : i = lastLabel hp
    · rw [if_pos hi, if_neg hjlast]
    · rw [if_neg hi]
      have hji' : j ≠ i := by intro h; rw [h] at hji2; exact lt_irrefl _ hji2
      rw [if_neg hji', if_neg hjlast]
  have hdetT : Matrix.det T = 1 := by
    rw [Matrix.det_of_isUpperTriangular hTtri]
    simp [T]
  have hA : A = Equiv.Perm.permMatrix Int sigma * lowerCumulativeMatrix p := by
    ext i j
    simp only [A, lowerCumulativeMatrix,
      Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq]
    rw [Finset.sum_eq_single (sigma i)]
    · simp
    · intro x _ hx
      rw [if_neg (fun h => hx h.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdetA : Matrix.det A = permSignInt sigma := by
    rw [hA, Matrix.det_mul, Matrix.det_permutation,
      det_lowerCumulativeMatrix]
    simp [permSignInt]
  have hdetB : Matrix.det B = permSignInt sigma := by
    show Matrix.det (T * A) = permSignInt sigma
    rw [Matrix.det_mul, hdetT, one_mul, hdetA]
  have hcol : ∀ x : Fin p, A x 0 = 1 := by
    intro x; simp [A]
  have hBfirst (i : Fin p) :
      B i 0 = if i = lastLabel hp then 1 else 0 := by
    show (T * A) i 0 = _
    by_cases hi : i = lastLabel hp
    · simp only [Matrix.mul_apply, T, Matrix.of_apply, hcol, mul_one, if_pos hi]
      simp [Finset.sum_ite_eq']
    · simp only [Matrix.mul_apply, T, Matrix.of_apply, hcol, mul_one, if_neg hi]
      have hrw : ∀ x : Fin p,
          (if x = i then (1:Int) else if x = lastLabel hp then -1 else 0)
            = (if x = i then 1 else 0) + (if x = lastLabel hp then -1 else 0) := by
        intro x
        by_cases hxi : x = i
        · subst hxi; simp [hi]
        · by_cases hxl : x = lastLabel hp
          · subst hxl; simp [hxi]
          · simp [hxi, hxl]
      simp_rw [hrw]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
  let e : Fin (p - 1 + 1) ≃ Fin p :=
    (Fin.castOrderIso (FoxNeuwirthChain.maximalIndex_eq hp)).toEquiv
  let B' : Matrix (Fin (p - 1 + 1)) (Fin (p - 1 + 1)) Int :=
    B.submatrix e e
  have he_zero : e 0 = 0 := by
    apply Fin.ext
    simp [e, Fin.castOrderIso]
  have he_last : e (Fin.last (p - 1)) = lastLabel hp := by
    apply Fin.ext
    simp [e, Fin.castOrderIso, lastLabel]
  have hdetB' : Matrix.det B' = permSignInt sigma := by
    simpa [B'] using hdetB
  have hB'first (i : Fin (p - 1 + 1)) :
      B' i 0 = if i = Fin.last (p - 1) then 1 else 0 := by
    have hiff : e i = lastLabel hp ↔ i = Fin.last (p - 1) := by
      rw [← he_last]; exact e.injective.eq_iff
    rw [show B' i 0 = B (e i) 0 from by simp [B', Matrix.submatrix_apply, he_zero]]
    rw [hBfirst]
    simp only [hiff]
  have hminor' :
      (B'.submatrix (Fin.last (p - 1)).succAbove Fin.succ).det =
        Matrix.det (cutBasisMatrix hp sigma) := by
    congr 1
    ext r k
    have hlast : coordinateLabel hp r ≠ lastLabel hp := by
      apply Fin.ne_of_val_ne
      have := r.2
      simp only [coordinateLabel, lastLabel]
      omega
    have hval : (e (Fin.succ k)).1 = k.1 + 1 := by
      simp [e, Fin.castOrderIso]
    have her : e ((Fin.last (p - 1)).succAbove r) = coordinateLabel hp r := by
      apply Fin.ext
      simp [e, Fin.castOrderIso, coordinateLabel, Fin.succAbove_last]
    have key : ∀ (a : Fin p) (f : Fin p → Int), a ≠ lastLabel hp →
        (∑ x, (if x = a then (1:Int) else if x = lastLabel hp then -1 else 0) * f x)
          = f a - f (lastLabel hp) := by
      intro a f ha
      have hrw : ∀ x : Fin p,
          (if x = a then (1:Int) else if x = lastLabel hp then -1 else 0) * f x
            = (if x = a then f a else 0) + (if x = lastLabel hp then -f (lastLabel hp) else 0) := by
        intro x
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · by_cases hxl : x = lastLabel hp
          · subst hxl; simp [hxa]
          · simp [hxa, hxl]
      simp_rw [hrw]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [sub_eq_add_neg]
    simp only [B', Matrix.submatrix_apply, her]
    show (T * A) (coordinateLabel hp r) (e (Fin.succ k)) = cutBasisMatrix hp sigma r k
    rw [Matrix.mul_apply]
    simp only [T, Matrix.of_apply, if_neg hlast]
    have hkey := key (coordinateLabel hp r) (fun x => A x (e (Fin.succ k))) hlast
    rw [hkey]
    simp only [A, Matrix.of_apply, cutBasisMatrix, hval]
    split_ifs <;> omega
  have hsum :
      (∑ i : Fin (p - 1 + 1),
        (-1 : Int) ^ i.1 * B' i 0 *
          (B'.submatrix i.succAbove Fin.succ).det) =
        (-1 : Int) ^ (p - 1) *
          Matrix.det (cutBasisMatrix hp sigma) := by
    rw [Finset.sum_eq_single (Fin.last (p - 1))]
    · rw [hB'first, if_pos rfl, Fin.val_last, hminor']
      ring
    · intro i hi hne
      simp [hB'first, hne]
    · simp
  have hcofactor :
      permSignInt sigma = (-1 : Int) ^ (p - 1) *
        Matrix.det (cutBasisMatrix hp sigma) := by
    calc
      permSignInt sigma = Matrix.det B' := hdetB'.symm
      _ = ∑ i : Fin (p - 1 + 1),
          (-1 : Int) ^ i.1 * B' i 0 *
            (B'.submatrix i.succAbove Fin.succ).det :=
        Matrix.det_succ_column_zero B'
      _ = (-1 : Int) ^ (p - 1) *
          Matrix.det (cutBasisMatrix hp sigma) := hsum
  have hunit : ((-1 : Int) ^ (p - 1)) * ((-1 : Int) ^ (p - 1)) = 1 := by
    rw [← pow_add]
    simp [two_mul]
  calc
    Matrix.det (cutBasisMatrix hp sigma)
        = 1 * Matrix.det (cutBasisMatrix hp sigma) := by simp
    _ = (((-1 : Int) ^ (p - 1)) * ((-1 : Int) ^ (p - 1))) *
          Matrix.det (cutBasisMatrix hp sigma) := by rw [hunit]
    _ = (-1 : Int) ^ (p - 1) * permSignInt sigma := by
      rw [hcofactor]
      ring
theorem selectedSimplex_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (sigma : Equiv.Perm (Fin p)) :
    g • selectedSimplex hp sigma =
      selectedSimplex hp ((PrimeSymmetry.toPerm hp g).symm.trans sigma) := by
  classical
  let tau : Equiv.Perm (Fin p) := PrimeSymmetry.toPerm hp g
  let sigma' : Equiv.Perm (Fin p) := tau.symm.trans sigma
  apply Simplex.ext
  intro i
  change (stageCell (selectedCode sigma) (stageIndex hp i)).relabel tau =
    stageCell (selectedCode sigma') (stageIndex hp i)
  apply BarredPermutation.ext
  · change tau.symm.trans (stageRank (selectedCode sigma) (stageIndex hp i)) =
      stageRank (selectedCode sigma') (stageIndex hp i)
    symm
    apply perm_eq_of_lt_iff
    intro x y
    change
      (stageRank (selectedCode sigma') (stageIndex hp i) x).1 <
          (stageRank (selectedCode sigma') (stageIndex hp i) y).1 ↔
        (stageRank (selectedCode sigma) (stageIndex hp i) (tau.symm x)).1 <
          (stageRank (selectedCode sigma) (stageIndex hp i) (tau.symm y)).1
    rw [stageRank_lt_iff, stageRank_lt_iff]
    congr 1 ;
      simp [stageKey, stageBlock, selectedCode, sigma', tau, retainedBars,
        removedBefore]
    rfl
  · rfl
theorem isSelected_toSimplex_iff
    (hp : Nat.Prime p) (z : Code p) :
    IsSelected hp (toSimplex hp z) ↔ z.bottom = z.top ∧ z.removal = 1 := by
  constructor
  · rintro ⟨sigma, hs⟩
    have hz : z = selectedCode sigma :=
      (toSimplex_injective hp) hs
    subst z
    simp
  · rintro ⟨hbt, hr⟩
    refine ⟨z.top, ?_⟩
    apply congrArg (toSimplex hp)
    apply Code.ext <;> simp [selectedCode, hbt, hr]
noncomputable def blockVertexMatrix
    (hp : Nat.Prime p) (z : Code p) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) Int :=
  fun r j => blockDifference hp (toSimplex hp z j.castSucc) r
theorem det_blockVertexMatrix
    (hp : Nat.Prime p) (z : Code p) :
    Matrix.det (blockVertexMatrix hp z) =
      (-1 : Int) ^ (p - 1) * coefficient z := by
  classical
  -- Taking adjacent differences in the final rank order changes the fixed label-difference
  -- basis by `(-1)^(p-1) * sign(bottom)`.  Taking successive column differences changes the
  -- retained-bar matrix into `removal.symm.permMatrix`, whose determinant is `sign(removal)`.
  have hfactor : blockVertexMatrix hp z =
      (cutBasisMatrix hp z.bottom) *
        (cumulativePermutationMatrix z.removal) := by
    ext r j
    have hblock (x : Fin p) :
        (stageBlock z (stageIndex hp j.castSucc) x : Int) =
          ∑ k : Fin (p - 1),
            if j ≤ z.removal.symm k ∧ k.1 < (z.bottom x).1 then 1 else 0 := by
      rw [sum_if_one_zero_eq_card]
      norm_cast
      rw [Fintype.card_subtype]
      unfold stageBlock
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_retainedBars_iff, stageIndex_val, Fin.val_castSucc, Fin.le_def]
    simp only [blockVertexMatrix, blockDifference, toSimplex_apply,
      stageCell_blockIndex, Matrix.mul_apply, cutBasisMatrix,
      cumulativePermutationMatrix, Matrix.of_apply]
    rw [hblock (coordinateLabel hp r), hblock (lastLabel hp),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs <;> omega
  rw [hfactor]
  rw [Matrix.det_mul]
  rw [det_cutBasisMatrix hp z.bottom]
  rw [det_cumulativePermutationMatrix z.removal]
  simp [coefficient, mul_assoc, mul_left_comm, mul_comm]
theorem determinant_zero_toSimplex
    (hp : Nat.Prime p) (z : Code p) :
    (mapAt hp 0).determinant (toSimplex hp z) =
      ((Matrix.det (blockVertexMatrix hp z) : Int) : Real) := by
  classical
  unfold AffineVertexMap.determinant
  let A := (mapAt hp 0).augmentedMatrix (toSimplex hp z)
  have hminor :
      A.submatrix (Fin.last (p - 1)).succAbove (Fin.last (p - 1)).succAbove =
        (Int.castRingHom Real).mapMatrix (blockVertexMatrix hp z) := by
    ext r j
    have hnot : ¬ (stageCell z (stageIndex hp j.castSucc)).IsTop := by
      have h := toSimplex_isTop_iff_last hp z j.castSucc
      rw [toSimplex_apply] at h
      rw [h]
      have := j.isLt; simp only [Fin.val_castSucc]; omega
    simp [A, AffineVertexMap.augmentedMatrix, blockVertexMatrix,
      Fin.succAbove_last_apply, mapAt, hnot]
  rw [Matrix.det_succ_column A (Fin.last (p - 1))]
  rw [Finset.sum_eq_single (Fin.last (p - 1))]
  · rw [hminor, ← RingHom.map_det]
    have hsq : ((-1 : Real)) ^ (p - 1) * (-1) ^ (p - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    simp [A, AffineVertexMap.augmentedMatrix, hsq]
  · intro i hi hne
    rcases Fin.eq_castSucc_or_eq_last i with ⟨q, rfl⟩ | rfl
    · have htop : (stageCell z (lastStage hp)).IsTop := by
        have h : (toSimplex hp z (Fin.last (p - 1))).IsTop :=
          (toSimplex_isTop_iff_last hp z (Fin.last (p - 1))).2 (by simp)
        simpa using h
      simp [A, AffineVertexMap.augmentedMatrix, mapAt, htop]
    · exact (hne rfl).elim
  · simp
theorem determinant_zero_ne_zero
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    (mapAt hp 0).determinant s ≠ 0 := by
  let z := simplexToCode hp s
  have hs : toSimplex hp z = s := toSimplex_simplexToCode hp s
  rw [← hs]
  have hdet : Matrix.det (blockVertexMatrix hp z) ≠ 0 := by
    rw [det_blockVertexMatrix hp z]
    rcases permSignInt_eq_one_or_neg_one z.bottom with hb | hb <;>
      rcases permSignInt_eq_one_or_neg_one z.removal with hr | hr <;>
      simp [coefficient, hb, hr]
  rw [determinant_zero_toSimplex hp z]
  exact_mod_cast hdet
theorem continuous_determinant_mapAt
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    Continuous fun epsilon : Real => (mapAt hp epsilon).determinant s := by
  unfold AffineVertexMap.determinant
  have hcont : Continuous fun epsilon : Real =>
      (mapAt hp epsilon).augmentedMatrix s := by
    refine continuous_matrix fun r i => ?_
    simp only [AffineVertexMap.augmentedMatrix]
    refine Fin.lastCases ?_ (fun q => ?_) r
    · simp only [Fin.lastCases_last]
      exact continuous_const
    · simp only [Fin.lastCases_castSucc, mapAt]
      by_cases htop : (s i).IsTop
      · simp only [if_pos htop]; fun_prop
      · simp only [if_neg htop]; fun_prop
  exact hcont.matrix_det
theorem exists_common_positive_sign_neighborhood
    {ι : Type*} [Fintype ι]
    (f : ι → Real → Real)
    (hf : ∀ i, Continuous (f i))
    (h0 : ∀ i, f i 0 ≠ 0) :
    ∃ epsilon : Real, 0 < epsilon ∧
      ∀ i, (0 < f i epsilon ↔ 0 < f i 0) ∧
        (f i epsilon < 0 ↔ f i 0 < 0) := by
  classical
  let U : Set Real := {x | ∀ i,
    (0 < f i x ↔ 0 < f i 0) ∧ (f i x < 0 ↔ f i 0 < 0)}
  have hUopen : IsOpen U := by
    unfold U
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    rcases lt_or_gt_of_ne (h0 i) with hneg | hpos
    · have hset :
          {x | (0 < f i x ↔ 0 < f i 0) ∧ (f i x < 0 ↔ f i 0 < 0)} =
            {x | f i x < 0} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, h2⟩; exact h2.2 hneg
        · intro hx
          exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
            ⟨fun _ => hneg, fun _ => hx⟩⟩
      rw [hset]
      exact isOpen_lt (hf i) continuous_const
    · have hset :
          {x | (0 < f i x ↔ 0 < f i 0) ∧ (f i x < 0 ↔ f i 0 < 0)} =
            {x | 0 < f i x} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, _⟩; exact h1.2 hpos
        · intro hx
          exact ⟨⟨fun _ => hpos, fun _ => hx⟩,
            ⟨fun h => by linarith, fun h => by linarith⟩⟩
      rw [hset]
      exact isOpen_lt continuous_const (hf i)
  have h0U : 0 ∈ U := by
    intro i
    constructor <;> rfl
  rcases Metric.isOpen_iff.mp hUopen 0 h0U with ⟨delta, hdelta, hball⟩
  refine ⟨delta / 2, half_pos hdelta, ?_⟩
  apply hball
  rw [Metric.mem_ball, Real.dist_eq]
  simpa using (abs_lt.2 ⟨by linarith, by linarith⟩)
noncomputable def epsilon (hp : Nat.Prime p) : Real :=
  Classical.choose (exists_common_positive_sign_neighborhood
    (fun (s : Simplex p (p - 1)) (e : Real) => (mapAt hp e).determinant s)
    (continuous_determinant_mapAt hp)
    (determinant_zero_ne_zero hp))
theorem epsilon_pos (hp : Nat.Prime p) : 0 < epsilon hp :=
  (Classical.choose_spec (exists_common_positive_sign_neighborhood
    (fun (s : Simplex p (p - 1)) (e : Real) => (mapAt hp e).determinant s)
    (continuous_determinant_mapAt hp)
    (determinant_zero_ne_zero hp))).1
theorem determinant_sign_preserved
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    (0 < (mapAt hp (epsilon hp)).determinant s ↔
      0 < (mapAt hp 0).determinant s) ∧
    ((mapAt hp (epsilon hp)).determinant s < 0 ↔
      (mapAt hp 0).determinant s < 0) :=
  (Classical.choose_spec (exists_common_positive_sign_neighborhood
    (fun (s : Simplex p (p - 1)) (e : Real) => (mapAt hp e).determinant s)
    (continuous_determinant_mapAt hp)
    (determinant_zero_ne_zero hp))).2 s
noncomputable def referenceMap
    (hp : Nat.Prime p) : AffineVertexMap p (p - 1) :=
  mapAt hp (epsilon hp)
theorem referenceMap_regular
    (hp : Nat.Prime p) : (referenceMap hp).IsRegular := by
  intro s
  have h0 := determinant_zero_ne_zero hp s
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · exact ne_of_lt ((determinant_sign_preserved hp s).2.2 hneg)
  · exact ne_of_gt ((determinant_sign_preserved hp s).1.2 hpos)
theorem perm_eq_one_of_strictMono
    {n : Nat} (sigma : Equiv.Perm (Fin n))
    (hmono : StrictMono sigma) : sigma = 1 := by
  let e : Fin n ≃o Fin n :=
    StrictMono.orderIsoOfSurjective sigma hmono sigma.surjective
  apply Equiv.ext
  intro i
  apply Fin.ext
  simpa [e] using Fin.coe_orderIso_apply e i
theorem strictOrder_eq_of_top_weight_pos
    (hp : Nat.Prime p) (z : Code p) (w : StandardSimplex (p - 1))
    (hwtop : 0 < w (Fin.last (p - 1)))
    (hzero : ∀ r, (referenceMap hp).value (toSimplex hp z) w r = 0)
    (label : Fin p) : z.bottom label = z.top label := by
  have hnotTopT : ∀ j : Fin (p - 1), ¬(toSimplex hp z j.castSucc).IsTop := by
    intro j htop
    have hj := (toSimplex_isTop_iff_last hp z j.castSucc).1 htop
    simp only [Fin.val_castSucc] at hj
    have := j.2; omega
  have htopLastT : (toSimplex hp z (Fin.last (p - 1))).IsTop :=
    (toSimplex_isTop_iff_last hp z (Fin.last (p - 1))).2 (by simp)
  have hliftNonTop : ∀ (j : Fin (p - 1)) (u : Fin p),
      liftedVertexValue hp (epsilon hp) (toSimplex hp z j.castSucc) u
        = ((toSimplex hp z j.castSucc).blockIndex u : Real) := by
    intro j u
    simp only [liftedVertexValue, if_neg (hnotTopT j)]
  have hliftLast : ∀ (u : Fin p),
      liftedVertexValue hp (epsilon hp) (toSimplex hp z (Fin.last (p - 1))) u
        = -(epsilon hp) * (triangular (z.top u).1 : Real) := by
    intro u
    simp only [liftedVertexValue, if_pos htopLastT]
    have hrank : ((toSimplex hp z (Fin.last (p - 1))).rank u) = z.top u := by
      simp only [toSimplex_apply, stageCell, stageIndex_last, stageRank_last hp]
    rw [hrank]
  have hadj : ∀ k : Fin (p - 1),
      z.top (z.bottom.symm (stageIndex hp k.castSucc)) <
        z.top (z.bottom.symm (stageIndex hp k.succ)) := by
    intro k
    set x := z.bottom.symm (stageIndex hp k.castSucc) with hxdef
    set y := z.bottom.symm (stageIndex hp k.succ) with hydef
    have hbottom_xy : (z.bottom x).1 ≤ (z.bottom y).1 := by
      simp only [hxdef, hydef, Equiv.apply_symm_apply, stageIndex_val,
        Fin.val_castSucc, Fin.val_succ]
      omega
    have hnonnegative : 0 ≤ ∑ j : Fin (p - 1),
        w j.castSucc * (((toSimplex hp z j.castSucc).blockIndex y : Real) -
          (toSimplex hp z j.castSucc).blockIndex x) := by
      apply Finset.sum_nonneg
      intro j hj
      apply mul_nonneg (StandardSimplex.nonneg w _)
      apply sub_nonneg.mpr
      have hblocks :
          (toSimplex hp z j.castSucc).blockIndex x ≤
            (toSimplex hp z j.castSucc).blockIndex y := by
        simpa only [toSimplex_apply, stageCell_blockIndex] using
          stageBlock_mono z (stageIndex hp j.castSucc) hbottom_xy
      exact_mod_cast hblocks
    have hraw := weighted_lifted_difference_eq_zero hp (epsilon hp)
      (toSimplex hp z) w hzero y x
    rw [Fin.sum_univ_castSucc] at hraw
    have hraw2 :
        (∑ j : Fin (p - 1),
          w j.castSucc * (((toSimplex hp z j.castSucc).blockIndex y : Real) -
            (toSimplex hp z j.castSucc).blockIndex x)) +
          w (Fin.last (p - 1)) *
            (-(epsilon hp) * (triangular (z.top y).1 : Real) -
              -(epsilon hp) * (triangular (z.top x).1 : Real)) = 0 := by
      have hcongr :
          (∑ j : Fin (p - 1),
            w j.castSucc * (((toSimplex hp z j.castSucc).blockIndex y : Real) -
              (toSimplex hp z j.castSucc).blockIndex x)) +
            w (Fin.last (p - 1)) *
              (-(epsilon hp) * (triangular (z.top y).1 : Real) -
                -(epsilon hp) * (triangular (z.top x).1 : Real)) =
          (∑ i : Fin (p - 1),
            w i.castSucc *
              (liftedVertexValue hp (epsilon hp) (toSimplex hp z i.castSucc) y -
                liftedVertexValue hp (epsilon hp) (toSimplex hp z i.castSucc) x)) +
            w (Fin.last (p - 1)) *
              (liftedVertexValue hp (epsilon hp) (toSimplex hp z (Fin.last (p - 1))) y -
                liftedVertexValue hp (epsilon hp) (toSimplex hp z (Fin.last (p - 1))) x) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          rw [hliftNonTop j y, hliftNonTop j x]
        · rw [hliftLast y, hliftLast x]
      rw [hcongr]
      exact hraw
    have hsum_eq :
        (∑ j : Fin (p - 1),
          w j.castSucc * (((toSimplex hp z j.castSucc).blockIndex y : Real) -
            (toSimplex hp z j.castSucc).blockIndex x)) =
          epsilon hp * w (Fin.last (p - 1)) *
            ((triangular (z.top y).1 : Real) - triangular (z.top x).1) := by
      linear_combination hraw2
    have hscale : 0 < epsilon hp * w (Fin.last (p - 1)) :=
      mul_pos (epsilon_pos hp) hwtop
    have hle : (triangular (z.top x).1 : Real) ≤ triangular (z.top y).1 := by
      nlinarith [hnonnegative, hsum_eq, hscale]
    have hxy : x ≠ y := by
      intro hxy
      have hcontra := congrArg z.bottom hxy
      simp only [hxdef, hydef, Equiv.apply_symm_apply] at hcontra
      have hval : (stageIndex hp k.castSucc).1 = (stageIndex hp k.succ).1 := by
        rw [hcontra]
      simp only [stageIndex_val, Fin.val_castSucc, Fin.val_succ] at hval
      omega
    have hne : (z.top x).1 ≠ (z.top y).1 := fun h =>
      hxy (z.top.injective (Fin.ext h))
    have hlt : (triangular (z.top x).1 : Real) < triangular (z.top y).1 :=
      lt_of_le_of_ne hle (fun h => hne (triangular_injective (by exact_mod_cast h)))
    have htriNat : triangular (z.top x).1 < triangular (z.top y).1 := by
      exact_mod_cast hlt
    apply Fin.lt_def.mpr
    by_contra hnot
    have hyx : (z.top y).1 ≤ (z.top x).1 := Nat.le_of_not_gt hnot
    have htriLe := triangular_strictMono.monotone hyx
    omega
  let e : Fin (p - 1 + 1) ≃o Fin p := Fin.castOrderIso (FoxNeuwirthChain.maximalIndex_eq hp)
  let tau : Equiv.Perm (Fin p) := z.bottom.symm.trans z.top
  have hcomp : StrictMono (tau ∘ e) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro k
    have hk := hadj k
    have he1 : e k.castSucc = stageIndex hp k.castSucc := by
      apply Fin.ext; simp [e, Fin.castOrderIso, stageIndex_val]
    have he2 : e k.succ = stageIndex hp k.succ := by
      apply Fin.ext; simp [e, Fin.castOrderIso, stageIndex_val]
    simp only [Function.comp, he1, he2]
    show tau (stageIndex hp k.castSucc) < tau (stageIndex hp k.succ)
    simpa only [tau, Equiv.coe_trans, Function.comp] using hk
  have htau : StrictMono tau := by
    intro a b hab
    have := hcomp (a := e.symm a) (b := e.symm b) (e.symm.strictMono hab)
    simpa only [Function.comp, Equiv.apply_symm_apply, OrderIso.apply_symm_apply] using this
  have htauone : tau = 1 := perm_eq_one_of_strictMono tau htau
  have hperm : z.bottom = z.top := by
    apply Equiv.ext
    intro x
    have hc := congrArg (fun ee : Equiv.Perm (Fin p) => ee (z.bottom x)) htauone
    have hc2 : z.top x = z.bottom x := by simpa [tau] using hc
    exact hc2.symm
  exact congrArg (fun ee : Equiv.Perm (Fin p) => ee label) hperm
theorem strictOrder_eq_of_positive_blockCombination
    (hp : Nat.Prime p) (z : Code p) (w : StandardSimplex (p - 1))
    (hwint : StandardSimplex.IsInterior w)
    (hzero : ∀ r, (referenceMap hp).value (toSimplex hp z) w r = 0)
    (label : Fin p) : z.bottom label = z.top label :=
  strictOrder_eq_of_top_weight_pos hp z w (hwint _) hzero label
theorem removal_eq_identity_of_top_weight_pos
    (hp : Nat.Prime p) (z : Code p) (w : StandardSimplex (p - 1))
    (hwtop : 0 < w (Fin.last (p - 1)))
    (hzero : ∀ r, (referenceMap hp).value (toSimplex hp z) w r = 0)
    (horder : z.bottom = z.top) (k : Fin (p - 1)) : z.removal k = k := by
  have hprefix : ∀ r : Fin (p - 1),
      (∑ j : Fin (p - 1),
        if j ≤ z.removal.symm r then w j.castSucc else 0) =
        epsilon hp * w (Fin.last (p - 1)) * (r.1 + 1) := by
    intro r
    let x := z.bottom.symm (stageIndex hp r.castSucc)
    let y := z.bottom.symm (stageIndex hp r.succ)
    have hnotTop : ∀ j : Fin (p - 1),
        ¬(toSimplex hp z j.castSucc).IsTop := by
      intro j htop
      have hj := (toSimplex_isTop_iff_last hp z j.castSucc).1 htop
      simp only [Fin.val_castSucc] at hj
      have := j.isLt
      omega
    have htopLast : (toSimplex hp z (Fin.last (p - 1))).IsTop :=
      (toSimplex_isTop_iff_last hp z (Fin.last (p - 1))).2 (by simp)
    have hnonTopDiff (j : Fin (p - 1)) :
        liftedVertexValue hp (epsilon hp) (toSimplex hp z j.castSucc) y -
            liftedVertexValue hp (epsilon hp) (toSimplex hp z j.castSucc) x =
          if j ≤ z.removal.symm r then 1 else 0 := by
      have hstage := stageBlock_adjacent_sub hp z (stageIndex hp j.castSucc) r
      simp only [stageIndex_val, Fin.val_castSucc] at hstage
      simp only [liftedVertexValue]
      rw [if_neg (hnotTop j), if_neg (hnotTop j)]
      simp only [toSimplex_apply, stageCell_blockIndex, x, y, Fin.le_def]
      exact_mod_cast hstage
    have htopDiff :
        liftedVertexValue hp (epsilon hp)
              (toSimplex hp z (Fin.last (p - 1))) y -
            liftedVertexValue hp (epsilon hp)
              (toSimplex hp z (Fin.last (p - 1))) x =
          -(epsilon hp) * (r.1 + 1) := by
      simp only [liftedVertexValue]
      rw [if_pos htopLast, if_pos htopLast]
      simp only [toSimplex_apply, stageIndex_last, stageCell, stageRank_last hp, x, y,
        horder, Equiv.apply_symm_apply, stageIndex_succ_val, stageIndex_castSucc_val]
      have htri : (triangular (r.1 + 1) : ℝ) - triangular r.1 = (r.1 : ℝ) + 1 := by
        exact_mod_cast triangular_succ_sub r.1
      linear_combination -(epsilon hp) * htri
    have hraw := weighted_lifted_difference_eq_zero hp (epsilon hp)
      (toSimplex hp z) w hzero y x
    rw [Fin.sum_univ_castSucc] at hraw
    have hcongr :
        (∑ j : Fin (p - 1),
              w j.castSucc *
                (liftedVertexValue hp (epsilon hp) (toSimplex hp z j.castSucc) y -
                  liftedVertexValue hp (epsilon hp) (toSimplex hp z j.castSucc) x)) +
            w (Fin.last (p - 1)) *
              (liftedVertexValue hp (epsilon hp)
                    (toSimplex hp z (Fin.last (p - 1))) y -
                liftedVertexValue hp (epsilon hp)
                    (toSimplex hp z (Fin.last (p - 1))) x) =
          (∑ j : Fin (p - 1),
              if j ≤ z.removal.symm r then w j.castSucc else 0) -
            epsilon hp * w (Fin.last (p - 1)) * (r.1 + 1) := by
      rw [htopDiff]
      rw [show (∑ j : Fin (p - 1), w j.castSucc *
              (liftedVertexValue hp (epsilon hp) (toSimplex hp z j.castSucc) y -
                liftedVertexValue hp (epsilon hp) (toSimplex hp z j.castSucc) x))
            = ∑ j : Fin (p - 1), if j ≤ z.removal.symm r then w j.castSucc else 0 from by
          apply Finset.sum_congr rfl
          intro j _
          rw [hnonTopDiff j]
          split_ifs <;> ring]
      ring
    rw [hcongr] at hraw
    nlinarith
  have hstrict : StrictMono z.removal.symm := by
    intro a b hab
    by_contra hnot
    have hleFin : z.removal.symm b ≤ z.removal.symm a :=
      le_of_not_gt hnot
    have hsumle :
        (∑ j : Fin (p - 1),
          if j ≤ z.removal.symm b then w j.castSucc else 0) ≤
        (∑ j : Fin (p - 1),
          if j ≤ z.removal.symm a then w j.castSucc else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      split_ifs with hjb hja
      · exact le_rfl
      · exact False.elim (hja (le_trans hjb hleFin))
      · exact StandardSimplex.nonneg w j.castSucc
      · exact le_rfl
    rw [hprefix a, hprefix b] at hsumle
    have heps : 0 < epsilon hp * w (Fin.last (p - 1)) :=
      mul_pos (epsilon_pos hp) hwtop
    have hab' : (a.1 : ℝ) < (b.1 : ℝ) := by
      have : a.1 < b.1 := hab
      exact_mod_cast this
    nlinarith [hsumle, heps, hab', mul_pos heps (sub_pos.mpr hab')]
  have hone : z.removal.symm = 1 :=
    perm_eq_one_of_strictMono z.removal.symm hstrict
  have := congrArg (fun e : Equiv.Perm (Fin (p - 1)) => e k) hone
  have hinv : z.removal.symm k = k := by simpa using this
  have hforward := congrArg z.removal hinv
  simpa using hforward.symm
theorem removal_eq_identity_of_triangular_gaps
    (hp : Nat.Prime p) (z : Code p) (w : StandardSimplex (p - 1))
    (hwint : StandardSimplex.IsInterior w)
    (hzero : ∀ r, (referenceMap hp).value (toSimplex hp z) w r = 0)
    (horder : z.bottom = z.top) (k : Fin (p - 1)) : z.removal k = k :=
  removal_eq_identity_of_top_weight_pos hp z w (hwint _) hzero horder k
theorem hasInteriorZero_toSimplex_iff
    (hp : Nat.Prime p) (z : Code p) :
    (referenceMap hp).HasInteriorZero (toSimplex hp z) ↔
      z.bottom = z.top ∧ z.removal = 1 := by
  classical
  constructor
  · rintro ⟨w, hwint, hzero⟩
    have horder : z.bottom = z.top := by
      apply Equiv.ext
      intro label
      -- The positive bottom-vertex coefficient makes the block-coordinate combination strictly
      -- increasing in `bottom` order.  Equality with the triangular top direction forces the
      -- same strict order as `top`.
      exact strictOrder_eq_of_positive_blockCombination hp z w hwint hzero label
    have hremoval : z.removal = 1 := by
      apply Equiv.ext
      intro k
      -- Adjacent differences give the strictly increasing partial sums
      -- `sum_{j ≤ removal⁻¹(k)} w_j = epsilon * w_top * (k+1)`.
      exact removal_eq_identity_of_triangular_gaps hp z w hwint hzero horder k
    exact ⟨horder, hremoval⟩
  · rintro ⟨hbottom, hremoval⟩
    let sigma : Equiv.Perm (Fin p) := z.top
    have hz : z = selectedCode sigma := by
      apply Code.ext
      · simpa [sigma, selectedCode] using hbottom
      · simpa [selectedCode] using hremoval
      · simp [sigma, selectedCode]
    rw [hz]
    let denom : Real := 1 + (p - 1 : Real) * epsilon hp
    have hple : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hdenom : 0 < denom := by
      have heps := epsilon_pos hp
      have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      dsimp only [denom]
      nlinarith
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    have hjnot : ∀ j : Fin (p - 1), j.castSucc.1 ≠ p - 1 := by
      intro j; have := j.isLt; simp only [Fin.val_castSucc]; omega
    let w : StandardSimplex (p - 1) :=
      ⟨fun i => if i.1 = p - 1 then 1 / denom else epsilon hp / denom, by
        refine ⟨?_, ?_⟩
        · intro i
          dsimp only
          split_ifs
          · exact div_nonneg (by norm_num) hdenom.le
          · exact div_nonneg (epsilon_pos hp).le hdenom.le
        · rw [Fin.sum_univ_castSucc]
          simp only [hjnot, Fin.val_last, if_true, if_false, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hcast]
          field_simp
          ring⟩
    refine ⟨w, ?_, ?_⟩
    · intro i
      show 0 < if i.1 = p - 1 then 1 / denom else epsilon hp / denom
      split_ifs
      · exact div_pos (by norm_num) hdenom
      · exact div_pos (epsilon_pos hp) hdenom
    · intro r
      have hnotTop : ∀ j : Fin (p - 1),
          ¬(selectedSimplex hp sigma j.castSucc).IsTop := by
        intro j htop
        have hj :=
          (toSimplex_isTop_iff_last hp (selectedCode sigma) j.castSucc).1 htop
        simp only [Fin.val_castSucc] at hj
        have := j.isLt; omega
      have htopLast :
          (selectedSimplex hp sigma (Fin.last (p - 1))).IsTop :=
        (toSimplex_isTop_iff_last hp (selectedCode sigma)
          (Fin.last (p - 1))).2 (by simp)
      have hsumReal :
          (∑ j : Fin (p - 1),
            (blockDifference hp (selectedSimplex hp sigma j.castSucc) r : Real)) =
            (topDirection hp
              (selectedSimplex hp sigma (Fin.last (p - 1))) r : Real) := by
        exact_mod_cast sum_blockDifference_selected hp sigma r
      calc
        (referenceMap hp).value (selectedSimplex hp sigma) w r =
            (epsilon hp / denom) *
                (∑ j : Fin (p - 1),
                  (blockDifference hp
                    (selectedSimplex hp sigma j.castSucc) r : Real)) +
              (1 / denom) *
                (-epsilon hp *
                  (topDirection hp
                    (selectedSimplex hp sigma (Fin.last (p - 1))) r : Real)) := by
              rw [AffineVertexMap.value, Fin.sum_univ_castSucc]
              have hxne : ∀ x : Fin (p - 1), x.1 ≠ p - 1 := fun x => by
                have := x.isLt; omega
              simp [w, referenceMap, mapAt, hnotTop, htopLast, hjnot, hxne, Fin.val_last,
                Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
        _ = (epsilon hp / denom) *
                (topDirection hp
                  (selectedSimplex hp sigma (Fin.last (p - 1))) r : Real) +
              (1 / denom) *
                (-epsilon hp *
                  (topDirection hp
                    (selectedSimplex hp sigma (Fin.last (p - 1))) r : Real)) := by
              rw [hsumReal]
        _ = 0 := by ring
theorem determinantIndex_zero_toSimplex
    (hp : Nat.Prime p) (z : Code p) :
    AffineVertexMap.determinantIndex (p := p)
      ((mapAt hp 0).determinant (toSimplex hp z)) =
      ((((-1 : Int) ^ (p - 1) * coefficient z : Int) : ZMod p)) := by
  rw [determinant_zero_toSimplex hp z, det_blockVertexMatrix hp z]
  have hv : (-1 : Int) ^ (p - 1) * coefficient z = 1 ∨
      (-1 : Int) ^ (p - 1) * coefficient z = -1 := by
    have hpow : (-1 : Int) ^ (p - 1) = 1 ∨ (-1 : Int) ^ (p - 1) = -1 := by
      rcases Nat.even_or_odd (p - 1) with he | ho
      · exact Or.inl he.neg_one_pow
      · exact Or.inr ho.neg_one_pow
    have hcoeff : coefficient z = 1 ∨ coefficient z = -1 := by
      rcases permSignInt_eq_one_or_neg_one z.bottom with hb | hb <;>
        rcases permSignInt_eq_one_or_neg_one z.removal with hr | hr <;>
        simp [coefficient, hb, hr]
    rcases hpow with hp1 | hp1 <;> rcases hcoeff with hc1 | hc1 <;>
      simp [hp1, hc1]
  rcases hv with hvv | hvv <;> rw [hvv] <;>
    norm_num [AffineVertexMap.determinantIndex]
theorem localZeroIndex_toSimplex
    (hp : Nat.Prime p) (z : Code p) :
    (referenceMap hp).localZeroIndex (toSimplex hp z) =
      if z.bottom = z.top ∧ z.removal = 1 then
        (coefficient z : ZMod p)
      else 0 := by
  classical
  unfold AffineVertexMap.localZeroIndex
  rw [hasInteriorZero_toSimplex_iff hp z]
  split_ifs with hsel
  · have hsign := determinant_sign_preserved hp (toSimplex hp z)
    have hindex :
        AffineVertexMap.determinantIndex (p := p)
            ((referenceMap hp).determinant (toSimplex hp z)) =
          AffineVertexMap.determinantIndex (p := p)
            ((mapAt hp 0).determinant (toSimplex hp z)) := by
      unfold AffineVertexMap.determinantIndex referenceMap
      simp only [hsign.1, hsign.2]
    have hparity : (((-1 : Int) ^ (p - 1) : Int) : ZMod p) = 1 := by
      by_cases h2 : p = 2
      · subst p
        decide
      · have heven : Even (p - 1) := by
          have hodd : Odd p := hp.odd_of_ne_two h2
          rcases hodd with ⟨m, rfl⟩
          exact ⟨m, by omega⟩
        simpa [Even.neg_one_pow heven]
    calc
      AffineVertexMap.determinantIndex (p := p)
          ((referenceMap hp).determinant (toSimplex hp z)) =
          AffineVertexMap.determinantIndex (p := p)
            ((mapAt hp 0).determinant (toSimplex hp z)) := hindex
      _ = ((((-1 : Int) ^ (p - 1) * coefficient z : Int) : ZMod p)) :=
        determinantIndex_zero_toSimplex hp z
      _ = (coefficient z : ZMod p) := by
        rw [Int.cast_mul, hparity, one_mul]
  · simp [hsel]
theorem coveringTopCell_eq (hp : Nat.Prime p) :
    (PrimeOrbitCycle.coveringCycle hp).TopCell = Simplex p (p - 1) := by
  show Simplex p (p - 2 + 1) = Simplex p (p - 1)
  have := hp.two_le
  congr 1
  omega
noncomputable def topRepr
    (hp : Nat.Prime p) (q : PrimeOrbitCycle.TopOrbit hp) : Simplex p (p - 1) :=
  (coveringTopCell_eq hp) ▸ PrimeOrbitCycle.topRepresentative hp q
noncomputable def selectedFlagOfTopCell
    (hp : Nat.Prime p) (c : BarredPermutation.TopCell p) : Simplex p (p - 1) :=
  selectedSimplex hp c.1.rank
theorem selectedFlagOfTopCell_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (c : BarredPermutation.TopCell p) :
    selectedFlagOfTopCell hp (g • c) = g • selectedFlagOfTopCell hp c := by
  change selectedSimplex hp (g • c).1.rank =
    g • selectedSimplex hp c.1.rank
  have hrank : (g • c).1.rank =
      (PrimeSymmetry.toPerm hp g).symm.trans c.1.rank := rfl
  rw [hrank]
  exact (selectedSimplex_smul hp g c.1.rank).symm
abbrev SelectedOrbit (hp : Nat.Prime p) :=
  MulAction.orbitRel.Quotient (PrimeSymmetry hp) (BarredPermutation.TopCell p)
noncomputable instance selectedOrbitFintype (hp : Nat.Prime p) :
    Fintype (SelectedOrbit hp) := Fintype.ofFinite _
theorem smul_castDim (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    {d d' : ℕ} (hd : d = d') (s : Simplex p d) :
    g • (congrArg (Simplex p) hd ▸ s) = congrArg (Simplex p) hd ▸ (g • s) := by
  subst hd; rfl
noncomputable def selectedOrbitEquivTopSupport
    (hp : Nat.Prime p) :
    SelectedOrbit hp ≃
      {q : PrimeOrbitCycle.TopOrbit hp //
        IsSelected hp (topRepr hp q)} := by
  classical
  let toTop : SelectedOrbit hp → PrimeOrbitCycle.TopOrbit hp :=
    Quotient.map
      (fun c : BarredPermutation.TopCell p =>
        (coveringTopCell_eq hp).symm ▸ selectedFlagOfTopCell hp c)
      (by
        intro a b hab
        rcases hab with ⟨g, rfl⟩
        refine ⟨g, ?_⟩
        simp only [selectedFlagOfTopCell_smul]
        exact smul_castDim hp g (by have := hp.two_le; omega)
          (selectedFlagOfTopCell hp b))
  have toTop_selected (q : SelectedOrbit hp) :
      IsSelected hp (topRepr hp (toTop q)) := by
    obtain ⟨c, rfl⟩ := Quotient.exists_rep q
    have hclass :
        (Quotient.mk'' ((coveringTopCell_eq hp).symm ▸ selectedFlagOfTopCell hp c) :
            PrimeOrbitCycle.TopOrbit hp) =
          Quotient.mk'' (Quotient.out (toTop (Quotient.mk'' c))) := by
      rw [Quotient.out_eq']
      rfl
    rcases Quotient.exact hclass with ⟨g, hg⟩
    -- `orbitRel a b` means that a group element sends `b` to `a`.  Thus `hg` sends
    -- the chosen quotient representative to the selected flag, and its inverse sends the
    -- selected flag back to the representative.
    have hselected : IsSelected hp (g⁻¹ • selectedFlagOfTopCell hp c) := by
      rcases c with ⟨c, hc⟩
      refine ⟨((PrimeSymmetry.toPerm hp g⁻¹).symm.trans c.rank), ?_⟩
      simpa [selectedFlagOfTopCell, selectedSimplex_smul]
    have hd : p - 2 + 1 = p - 1 := by have := hp.two_le; omega
    have hgcast :
        g • topRepr hp (toTop (Quotient.mk'' c)) =
          selectedFlagOfTopCell hp c := by
      calc
        g • topRepr hp (toTop (Quotient.mk'' c)) =
            (coveringTopCell_eq hp) ▸
              (g • Quotient.out (toTop (Quotient.mk'' c))) := by
          change g • ((coveringTopCell_eq hp) ▸
              Quotient.out (toTop (Quotient.mk'' c))) =
            (coveringTopCell_eq hp) ▸
              (g • Quotient.out (toTop (Quotient.mk'' c)))
          have hproof : congrArg (Simplex p) hd = coveringTopCell_eq hp :=
            Subsingleton.elim _ _
          rw [← hproof]
          exact smul_castDim hp g hd (Quotient.out (toTop (Quotient.mk'' c)))
        _ = (coveringTopCell_eq hp) ▸
              ((coveringTopCell_eq hp).symm ▸ selectedFlagOfTopCell hp c) := by
          exact congrArg
            (fun s : (PrimeOrbitCycle.coveringCycle hp).TopCell =>
              (coveringTopCell_eq hp) ▸ s) hg
        _ = selectedFlagOfTopCell hp c := by
          exact (Equiv.cast (coveringTopCell_eq hp).symm).symm_apply_apply
            (selectedFlagOfTopCell hp c)
    have hcast :
        g⁻¹ • selectedFlagOfTopCell hp c =
          topRepr hp (toTop (Quotient.mk'' c)) := by
      have h := congrArg (fun s : Simplex p (p - 1) => g⁻¹ • s) hgcast
      simpa using h.symm
    simpa [hcast] using hselected
  refine Equiv.ofBijective
    (fun q => ⟨toTop q, toTop_selected q⟩) ?_
  constructor
  · intro qa qb hab
    obtain ⟨a, rfl⟩ := Quotient.exists_rep qa
    obtain ⟨b, rfl⟩ := Quotient.exists_rep qb
    have hquot :
        (Quotient.mk'' ((coveringTopCell_eq hp).symm ▸ selectedFlagOfTopCell hp a) :
          PrimeOrbitCycle.TopOrbit hp) =
        Quotient.mk'' ((coveringTopCell_eq hp).symm ▸ selectedFlagOfTopCell hp b) := by
      exact congrArg Subtype.val hab
    rcases Quotient.exact hquot with ⟨g, hg⟩
    apply Quotient.sound
    refine ⟨g, ?_⟩
    have hd' : p - 1 = p - 2 + 1 := by have := hp.two_le; omega
    have hsmul :
        g • ((coveringTopCell_eq hp).symm ▸ selectedFlagOfTopCell hp b) =
          (coveringTopCell_eq hp).symm ▸
            (g • selectedFlagOfTopCell hp b) := by
      change g • (congrArg (Simplex p) hd' ▸ selectedFlagOfTopCell hp b) =
        congrArg (Simplex p) hd' ▸ (g • selectedFlagOfTopCell hp b)
      exact smul_castDim hp g hd' (selectedFlagOfTopCell hp b)
    have hback :
        (coveringTopCell_eq hp).symm ▸
            (g • selectedFlagOfTopCell hp b) =
          (coveringTopCell_eq hp).symm ▸ selectedFlagOfTopCell hp a :=
      hsmul.symm.trans hg
    have hflags :
        g • selectedFlagOfTopCell hp b = selectedFlagOfTopCell hp a := by
      exact (Equiv.cast (coveringTopCell_eq hp).symm).injective hback
    apply Subtype.ext
    have hterminal (c : BarredPermutation.TopCell p) :
        selectedFlagOfTopCell hp c (Fin.last (p - 1)) = c.1 := by
      change stageCell (selectedCode c.1.rank)
        (stageIndex hp (Fin.last (p - 1))) = c.1
      rw [stageIndex_last, stageCell_last]
      apply BarredPermutation.ext
      · simp
      · simpa [BarredPermutation.IsTop] using c.2.symm
    have htop := congrArg
      (fun s : Simplex p (p - 1) => s (Fin.last (p - 1))) hflags
    change g • selectedFlagOfTopCell hp b (Fin.last (p - 1)) =
      selectedFlagOfTopCell hp a (Fin.last (p - 1)) at htop
    rw [hterminal b, hterminal a] at htop
    have hrank := congrArg BarredPermutation.rank htop
    apply BarredPermutation.ext
    · exact hrank
    · exact b.2.trans a.2.symm
  · rintro ⟨q, hq⟩
    rcases hq with ⟨sigma, hsigma⟩
    let c : BarredPermutation.TopCell p := BarredPermutation.TopCell.ofPerm sigma
    refine ⟨Quotient.mk'' c, ?_⟩
    apply Subtype.ext
    change Quotient.mk''
      ((coveringTopCell_eq hp).symm ▸ selectedFlagOfTopCell hp c) = q
    rw [← Quotient.out_eq' q]
    apply Quotient.sound
    have hrepr :
        (coveringTopCell_eq hp) ▸ Quotient.out q = selectedFlagOfTopCell hp c := by
      simpa [topRepr, PrimeOrbitCycle.topRepresentative,
        FiniteIncidenceCycle.topRepresentative, c, selectedFlagOfTopCell] using hsigma
    have hback :
        Quotient.out q =
          (coveringTopCell_eq hp).symm ▸ selectedFlagOfTopCell hp c := by
      apply eq_of_heq
      exact (((cast_heq (coveringTopCell_eq hp) (Quotient.out q)).symm.trans
        (heq_of_eq hrepr)).trans
        (cast_heq (coveringTopCell_eq hp).symm (selectedFlagOfTopCell hp c)).symm)
    exact ⟨1, by simp only [one_smul]; exact hback⟩
theorem card_selectedOrbit
    (hp : Nat.Prime p) :
    Fintype.card (SelectedOrbit hp) = FoxNeuwirth.referenceOrbitMultiplicity hp := by
  classical
  let X := BarredPermutation.TopCell p
  -- Relabelling makes the top cells a torsor for the full permutation group.
  letI fullPermAction : MulAction (Equiv.Perm (Fin p)) X := {
    smul sigma c :=
      ⟨c.1.relabel sigma,
        (BarredPermutation.isTop_relabel sigma c.1).2 c.2⟩
    one_smul c := by
      apply Subtype.ext
      exact BarredPermutation.relabel_one c.1
    mul_smul sigma tau c := by
      apply Subtype.ext
      apply BarredPermutation.ext
      · ext i
        rfl
      · rfl }
  let x0 : X := BarredPermutation.TopCell.evenRepresentative
  letI : MulAction.IsPretransitive (Equiv.Perm (Fin p)) X := by
    constructor
    intro a b
    refine ⟨a.1.rank.trans b.1.rank.symm, ?_⟩
    change (⟨a.1.relabel (a.1.rank.trans b.1.rank.symm),
      (BarredPermutation.isTop_relabel (a.1.rank.trans b.1.rank.symm) a.1).2 a.2⟩ : X) = b
    apply Subtype.ext
    apply BarredPermutation.ext
    · ext i
      simp [BarredPermutation.relabel]
    · exact a.2.trans b.2.symm
  letI : IsCancelSMul (Equiv.Perm (Fin p)) X := {
    toIsLeftCancelSMul := inferInstance
    right_cancel' sigma tau c h := by
      have hrank := congrArg (fun d : X => d.1.rank) h
      change sigma.symm.trans c.1.rank = tau.symm.trans c.1.rank at hrank
      have hinv : sigma.symm = tau.symm := by
        apply Equiv.ext
        intro i
        apply c.1.rank.injective
        exact congrArg (fun e : Equiv.Perm (Fin p) => e i) hrank
      have h := congrArg (fun e : Equiv.Perm (Fin p) => e.symm) hinv
      simpa using h }
  let e : SelectedOrbit hp ≃
      (Equiv.Perm (Fin p) ⧸ primeSymmetrySubgroup hp) :=
    MulAction.equivSubgroupOrbitsQuotientGroup x0
      (primeSymmetrySubgroup hp)
  change Fintype.card (SelectedOrbit hp) =
    Nat.card ((Equiv.Perm (Fin p)) ⧸ primeSymmetrySubgroup hp)
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr e
noncomputable def referenceIndex
    (hp : Nat.Prime p) : PrimeOrbitCycle.TopOrbit hp → ZMod p :=
  fun q => (referenceMap hp).localZeroIndex (topRepr hp q)
theorem orbitCycle_coefficient_eq
    (hp : Nat.Prime p) (q : PrimeOrbitCycle.TopOrbit hp) :
    (PrimeOrbitCycle.orbitCycle hp).coefficient q =
      (coefficient (simplexToCode hp (topRepr hp q)) : ZMod p) := by
  classical
  have hdim : p - 1 = (p - 2) + 1 := by have := hp.two_le; omega
  have h1 : (PrimeOrbitCycle.orbitCycle hp).coefficient q
      = (hdim ▸ TopFlagSubdivision.chain)
          (PrimeOrbitCycle.topRepresentative hp q) := rfl
  have hcast : Equiv.cast (congrArg (Simplex p) hdim) (topRepr hp q)
      = PrimeOrbitCycle.topRepresentative hp q := by
    apply eq_of_heq
    exact (cast_heq (congrArg (Simplex p) hdim) (topRepr hp q)).trans
      (cast_heq (coveringTopCell_eq hp)
        (PrimeOrbitCycle.topRepresentative hp q))
  rw [h1, ← hcast, transport_chain_apply hdim TopFlagSubdivision.chain (topRepr hp q),
    TopFlagSubdivision.chain_apply]
  congr 1
  rw [← integralCoefficient_toSimplex hp (simplexToCode hp (topRepr hp q)),
    toSimplex_simplexToCode]
theorem coefficient_mul_referenceIndex
    (hp : Nat.Prime p) (q : PrimeOrbitCycle.TopOrbit hp) :
    (PrimeOrbitCycle.orbitCycle hp).coefficient q * referenceIndex hp q =
      if IsSelected hp (topRepr hp q) then 1 else 0 := by
  classical
  let s := topRepr hp q
  let z := simplexToCode hp s
  have hs : toSimplex hp z = s := toSimplex_simplexToCode hp s
  rw [show referenceIndex hp q =
      (referenceMap hp).localZeroIndex (toSimplex hp z) by
        simp only [referenceIndex]; rw [hs]]
  rw [localZeroIndex_toSimplex hp z]
  have hiff : IsSelected hp (topRepr hp q) ↔ (z.bottom = z.top ∧ z.removal = 1) := by
    have h := isSelected_toSimplex_iff hp z
    rwa [hs] at h
  simp only [hiff]
  split_ifs with hsel
  · have hcoef : (PrimeOrbitCycle.orbitCycle hp).coefficient q =
        (coefficient z : ZMod p) := by
      exact orbitCycle_coefficient_eq hp q
    rw [hcoef]
    rcases permSignInt_eq_one_or_neg_one z.bottom with hb | hb <;>
      rcases permSignInt_eq_one_or_neg_one z.removal with hr | hr <;>
      simp [coefficient, hb, hr]
  · simp [hsel]
theorem referenceZeroCount_eq
    (hp : Nat.Prime p) :
    (PrimeOrbitCycle.orbitCycle hp).zeroCount (referenceIndex hp) =
      FoxNeuwirth.referenceSignedOrbitCount hp := by
  classical
  unfold FiniteIncidenceCycle.zeroCount
  rw [show (∑ q : PrimeOrbitCycle.TopOrbit hp,
      (PrimeOrbitCycle.orbitCycle hp).coefficient q * referenceIndex hp q) =
      Fintype.card {q : PrimeOrbitCycle.TopOrbit hp //
        IsSelected hp (topRepr hp q)} by
    simp_rw [coefficient_mul_referenceIndex hp]
    exact sum_if_one_zero_eq_card _]
  rw [Fintype.card_congr (selectedOrbitEquivTopSupport hp).symm]
  rw [card_selectedOrbit hp]
  rfl
noncomputable def model
    (hp : Nat.Prime p) : FiniteOrbitZeroCountModel hp where
  cycle := PrimeOrbitCycle.orbitCycle hp
  topSimplex := topRepr hp
  referenceMap := referenceMap hp
  referenceRegular := referenceMap_regular hp
  referenceIndex := referenceIndex hp
  referenceIndex_eq := by intro q; rfl
  referenceCount_eq := referenceZeroCount_eq hp
end ReferenceAffineOrbitCount
end FoxNeuwirthOrderComplex
namespace AAK
end AAK
end NRR


