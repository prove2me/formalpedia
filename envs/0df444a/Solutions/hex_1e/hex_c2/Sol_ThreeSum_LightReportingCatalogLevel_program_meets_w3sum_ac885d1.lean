-- Prove2me | solution 1 for ThreeSum.LightReportingCatalogLevel.program_meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T17:01:11.570827+00:00
-- url     : https://prove2.me/submissions/3b20059f-35be-4f85-b405-f2cc964b0a6a

import Definitions.hex_f1.hex_67.Def_Submission_ThreeSum_LightReportingCatalogBatch
import Definitions.hex_ed.hex_e2.Def_Submission_ThreeSum_LightReportingFilter
import Definitions.hex_0f.hex_2b.Def_Submission_ThreeSum_LightReportingCatalogLevel
import Theorems.hex_c0.hex_4b.Thm_Light_Ends_append
import Theorems.hex_84.hex_c5.Thm_Light_Exec_append
import Theorems.hex_12.hex_bc.Thm_Light_Meets_append
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_4a.hex_61.Thm_Light_SegN_getElem
import Theorems.hex_f1.hex_b8.Thm_Light_SegN_of_sameOutside
import Theorems.hex_9d.hex_5c.Thm_Light_Seg_of_sameOutside
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_db.hex_36.Thm_ThreeSumApsp_AbsLe_append
import Theorems.hex_c0.hex_40.Thm_ThreeSumApsp_AbsLe_getElem
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
import Theorems.hex_60.hex_62.Thm_ThreeSum_BlockEncoding_leftSubset_fromSubsets
import Theorems.hex_76.hex_b9.Thm_ThreeSum_BlockEncoding_rightSubset_fromSubsets
import Theorems.hex_63.hex_12.Thm_ThreeSum_BlockEncoding_row_leftSubset
import Theorems.hex_86.hex_7b.Thm_ThreeSum_BlockEncoding_row_outputSubset
import Theorems.hex_d8.hex_f6.Thm_ThreeSum_BlockEncoding_row_rightSubset
import Theorems.hex_63.hex_22.Thm_ThreeSum_BlockIndex_coordEquiv_val
import Theorems.hex_19.hex_c3.Thm_ThreeSum_BlockIndex_indexSet_card
import Theorems.hex_de.hex_2a.Thm_ThreeSum_BlockIndex_indexSet_subset
import Theorems.hex_92.hex_9d.Thm_ThreeSum_BlockIndex_indexSet_union
import Theorems.hex_2e.hex_df.Thm_ThreeSum_BlockIndex_index_unindex
import Theorems.hex_3c.hex_66.Thm_ThreeSum_BlockIndex_mem_indexSet
import Theorems.hex_bf.hex_5f.Thm_ThreeSum_BlockIndex_unindex_index
import Theorems.hex_f0.hex_bc.Thm_ThreeSum_BlockIndexedQuery_prefixIndices_card
import Theorems.hex_ed.hex_ba.Thm_ThreeSum_BlockMaskLayout_packedMasks_length
import Theorems.hex_94.hex_1e.Thm_ThreeSum_BlockMaskLayout_prefixMask_all
import Theorems.hex_ee.hex_51.Thm_ThreeSum_BlockMaskLayout_prefixMask_zero
import Theorems.hex_82.hex_80.Thm_ThreeSum_BlockMaskLayout_rawMasks_length
import Theorems.hex_a6.hex_14.Thm_ThreeSum_BlockRows_flat_row
import Theorems.hex_0e.hex_ff.Thm_ThreeSum_BlockRows_mem_flat
import Theorems.hex_31.hex_17.Thm_ThreeSum_BlockRows_mem_join
import Theorems.hex_f2.hex_7f.Thm_ThreeSum_BlockRows_mem_prefixIndices
import Theorems.hex_cd.hex_ac.Thm_ThreeSum_BlockRows_mem_row
import Theorems.hex_66.hex_a2.Thm_ThreeSum_BlockRows_row_flat
import Theorems.hex_dd.hex_00.Thm_ThreeSum_BlockRows_row_inter
import Theorems.hex_b8.hex_60.Thm_ThreeSum_BlockRows_row_join
import Theorems.hex_8f.hex_b4.Thm_ThreeSum_BlockRows_row_sdiff
import Theorems.hex_13.hex_af.Thm_ThreeSum_BlockRows_row_union
import Theorems.hex_ad.hex_80.Thm_ThreeSum_BoxStages_mem_prefix
import Theorems.hex_b8.hex_6f.Thm_ThreeSum_BoxStages_prefix_all
import Theorems.hex_a1.hex_05.Thm_ThreeSum_BoxStages_prefix_zero
import Theorems.hex_4c.hex_3a.Thm_ThreeSum_BoxStages_stageValue_all
import Theorems.hex_7f.hex_36.Thm_ThreeSum_BoxStages_stageValue_zero
import Theorems.hex_6e.hex_f3.Thm_ThreeSum_ExplicitLayers_leaves_length
import Theorems.hex_44.hex_5d.Thm_ThreeSum_ExplicitLayers_missing_length
import Theorems.hex_35.hex_bc.Thm_ThreeSum_ExplicitLayers_valueSum_zero
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_4f.hex_10.Thm_ThreeSum_LightBlockBoxes_program_meets
import Theorems.hex_79.hex_e0.Thm_ThreeSum_LightBlockQuery_meets
import Theorems.hex_d8.hex_d3.Thm_ThreeSum_LightBlockQuery_program_meets
import Definitions.hex_85.hex_7b.Def_WeightedCache3SUM_Alias_180c3abfd6d390ad
import Theorems.hex_e5.hex_c9.Thm_ThreeSum_LightBoxStages_program_meets
import Definitions.hex_65.hex_ff.Def_WeightedCache3SUM_Alias_443601c744eb157d
import Theorems.hex_78.hex_19.Thm_ThreeSum_LightBoxSum_partialSum_length
import Theorems.hex_40.hex_c0.Thm_ThreeSum_LightBoxSum_program_meets
import Definitions.hex_69.hex_b5.Def_WeightedCache3SUM_Alias_84a6d1c69132a490
import Theorems.hex_5f.hex_2c.Thm_ThreeSum_LightCanonicalBoxSum_program_meets
import Definitions.hex_58.hex_2c.Def_WeightedCache3SUM_Alias_673095557addf664
import Theorems.hex_99.hex_fa.Thm_ThreeSum_LightDownsetAddress_program_meets
import Definitions.hex_2f.hex_7a.Def_WeightedCache3SUM_Alias_31257a44f822c74e
import Theorems.hex_4c.hex_ca.Thm_ThreeSum_LightDownsetSize_program_meets
import Theorems.hex_b6.hex_4f.Thm_ThreeSum_LightExplicitSum_meets
import Theorems.hex_cf.hex_30.Thm_ThreeSum_LightExplicitSum_program_meets
import Theorems.hex_cf.hex_73.Thm_ThreeSum_LightLeafSum_meets
import Theorems.hex_02.hex_4d.Thm_ThreeSum_LightLeafSum_partialSum_length
import Theorems.hex_2b.hex_31.Thm_ThreeSum_LightLeafSum_program_meets
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Definitions.hex_d3.hex_ef.Def_WeightedCache3SUM_Alias_2ab790e73b946b9f
import Theorems.hex_de.hex_b7.Thm_ThreeSum_LightMaskMinimum_program_meets
import Definitions.hex_f8.hex_16.Def_WeightedCache3SUM_Alias_c287aeb916bf4368
import Theorems.hex_43.hex_2a.Thm_ThreeSum_LightMaskUnion_program_meets
import Definitions.hex_8f.hex_82.Def_WeightedCache3SUM_Alias_e3ff37f6db941441
import Theorems.hex_fa.hex_3e.Thm_ThreeSum_LightQueryBox_program_meets
import Definitions.hex_94.hex_c8.Def_WeightedCache3SUM_Alias_daea56ef26e5693b
import Theorems.hex_93.hex_9d.Thm_ThreeSum_LightQueryEnumeration_program_meets
import Definitions.hex_b4.hex_e1.Def_WeightedCache3SUM_Alias_874c626a95c648fa
import Theorems.hex_dd.hex_16.Thm_ThreeSum_LightQueryWeights_program_meets
import Definitions.hex_5a.hex_92.Def_WeightedCache3SUM_Alias_4b4040d8de1fb856
import Theorems.hex_65.hex_a9.Thm_ThreeSum_LightRadixKeys_program_meets
import Definitions.hex_f1.hex_66.Def_WeightedCache3SUM_Alias_32e47c9a32bb047b
import Theorems.hex_b7.hex_c5.Thm_ThreeSum_LightRadixRows_program_meets
import Theorems.hex_0f.hex_33.Thm_ThreeSum_LightReportingAffine_meets
import Theorems.hex_79.hex_39.Thm_ThreeSum_LightReportingAffine_program_meets
import Definitions.hex_19.hex_10.Def_WeightedCache3SUM_Alias_a2917ec7b7f9f23f
import Definitions.hex_c1.hex_c7.Def_WeightedCache3SUM_Alias_bb907f0b533f0452
import Definitions.hex_c0.hex_e7.Def_WeightedCache3SUM_Alias_7f1c96094f5b1c13
import Definitions.hex_10.hex_e4.Def_WeightedCache3SUM_Alias_00b35c3259394183
import Definitions.hex_57.hex_69.Def_WeightedCache3SUM_Alias_62113581f113eb47
import Theorems.hex_1e.hex_c1.Thm_ThreeSum_LightReportingFilter_mem_selected
import Theorems.hex_5a.hex_2d.Thm_ThreeSum_LightReportingFilter_program_meets
import Theorems.hex_ef.hex_1b.Thm_ThreeSum_LightReportingFilter_selected_zero
import Definitions.hex_18.hex_3d.Def_WeightedCache3SUM_Alias_166ac700a68b6c71
import Theorems.hex_30.hex_1a.Thm_ThreeSum_LightReportingPackKeys_program_meets
import Definitions.hex_2d.hex_0e.Def_WeightedCache3SUM_Alias_8a2cd73670b38080
import Definitions.hex_98.hex_a1.Def_WeightedCache3SUM_Alias_f4a3749c14d0f5f9
import Definitions.hex_b3.hex_e1.Def_WeightedCache3SUM_Alias_a2387e9e7b890e99
import Definitions.hex_58.hex_92.Def_WeightedCache3SUM_Alias_a02564c7d1f1443e
import Definitions.hex_1d.hex_a5.Def_WeightedCache3SUM_Alias_7aba91d69ad782cd
import Theorems.hex_9d.hex_f2.Thm_ThreeSum_LightReportingSuffixBoxes_program_meets
import Definitions.hex_95.hex_9f.Def_WeightedCache3SUM_Alias_1d08961f6f3268cd
import Definitions.hex_75.hex_47.Def_WeightedCache3SUM_Alias_b15542bf609bcf98
import Definitions.hex_cf.hex_ee.Def_WeightedCache3SUM_Alias_4b224c9ee30c137c
import Definitions.hex_6c.hex_3b.Def_WeightedCache3SUM_Alias_19b3e85e5c649202
import Definitions.hex_09.hex_9d.Def_WeightedCache3SUM_Alias_16a1ef9ca6dc708f
import Theorems.hex_6b.hex_2b.Thm_ThreeSum_LightReportingSuffixLower_scanMask_all
import Theorems.hex_f0.hex_ab.Thm_ThreeSum_LightReportingSuffixLower_scanMask_zero
import Definitions.hex_4d.hex_6a.Def_WeightedCache3SUM_Alias_362a3b2d8940306a
import Definitions.hex_f0.hex_1b.Def_WeightedCache3SUM_Alias_40e937d67ef507b4
import Definitions.hex_9a.hex_d5.Def_WeightedCache3SUM_Alias_dfc7d85d435022ae
import Definitions.hex_29.hex_38.Def_WeightedCache3SUM_Alias_c19df7a51d8d0351
import Definitions.hex_7e.hex_a8.Def_WeightedCache3SUM_Alias_1c576168946d3ece
import Theorems.hex_5b.hex_f0.Thm_ThreeSum_LightReportingSuffixSum_partialSum_length
import Definitions.hex_cc.hex_8b.Def_WeightedCache3SUM_Alias_dc0a334da481a327
import Definitions.hex_57.hex_74.Def_WeightedCache3SUM_Alias_3cbba57b9f47c556
import Theorems.hex_82.hex_8f.Thm_ThreeSum_LightSign_program_meets
import Theorems.hex_40.hex_b3.Thm_ThreeSum_LightSignedBoxSetup_meets
import Theorems.hex_ef.hex_6a.Thm_ThreeSum_LightSignedBoxSetup_program_meets
import Theorems.hex_a9.hex_1e.Thm_ThreeSum_LightSignedLeafBatch_meets
import Theorems.hex_18.hex_8e.Thm_ThreeSum_LightSignedLeafCell_meets
import Definitions.hex_4f.hex_b1.Def_WeightedCache3SUM_Alias_d9b8d9638683d951
import Theorems.hex_38.hex_99.Thm_ThreeSum_LightSignedLeafGeneral_program_meets
import Theorems.hex_6c.hex_e2.Thm_ThreeSum_LightSignedLeafTable_meets
import Theorems.hex_de.hex_e3.Thm_ThreeSum_LightSignedLeafTable_program_meets
import Theorems.hex_34.hex_b0.Thm_ThreeSum_LightSignedLeaf_meets
import Theorems.hex_26.hex_bf.Thm_ThreeSum_LightSignedLeaf_program_meets
import Theorems.hex_34.hex_a6.Thm_ThreeSum_LightSparseQuery_meets
import Theorems.hex_12.hex_1e.Thm_ThreeSum_LightSparseQuery_program_meets
import Definitions.hex_97.hex_d7.Def_WeightedCache3SUM_Alias_5c1e55e66cf081b7
import Theorems.hex_08.hex_c4.Thm_ThreeSum_LightStageLookup_program_meets
import Definitions.hex_77.hex_af.Def_WeightedCache3SUM_Alias_f29d07b5f5ce2e2c
import Theorems.hex_e6.hex_79.Thm_ThreeSum_LightSubsetEnumerationSetup_program_meets
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_bf.hex_8a.Thm_ThreeSum_LightSubsetEnumeration_output_length
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
import Theorems.hex_7d.hex_72.Thm_ThreeSum_LightSubsetEnumeration_program_meets
import Definitions.hex_30.hex_5c.Def_WeightedCache3SUM_Alias_037fdff845f4735d
import Definitions.hex_ed.hex_55.Def_WeightedCache3SUM_Alias_8a94481881de516b
import Theorems.hex_da.hex_b9.Thm_ThreeSum_LightSubsetSetup_program_meets
import Definitions.hex_d5.hex_84.Def_WeightedCache3SUM_Alias_faf0bf412734022a
import Theorems.hex_ca.hex_bd.Thm_ThreeSum_LightWeightedEnumeration_output_length
import Theorems.hex_94.hex_6d.Thm_ThreeSum_LightWeightedEnumeration_output_zero
import Theorems.hex_b2.hex_27.Thm_ThreeSum_LightWeightedEnumeration_program_meets
import Theorems.hex_d1.hex_dd.Thm_ThreeSum_LightWeightedEnumeration_total_succ
import Theorems.hex_79.hex_35.Thm_ThreeSum_LightWeightedEnumeration_total_zero
import Definitions.hex_bb.hex_02.Def_WeightedCache3SUM_Alias_c0e528b1e0cee255
import Definitions.hex_78.hex_e7.Def_WeightedCache3SUM_Alias_44f02ed11cdb23f7
import Theorems.hex_bf.hex_60.Thm_ThreeSum_LightZetaCell_program_meets
import Definitions.hex_0e.hex_34.Def_WeightedCache3SUM_Alias_d110f06b53aa1a96
import Theorems.hex_0f.hex_9f.Thm_ThreeSum_LightZetaPass_program_meets
import Definitions.hex_68.hex_69.Def_WeightedCache3SUM_Alias_197272b1cee37ac5
import Theorems.hex_9c.hex_d3.Thm_ThreeSum_LightZetaStages_program_meets
import Theorems.hex_2c.hex_10.Thm_ThreeSum_MaskDifference_subsetMask_empty
import Theorems.hex_32.hex_b6.Thm_ThreeSum_MaskUnion_scanSet_all
import Theorems.hex_25.hex_a6.Thm_ThreeSum_MaskUnion_scanSet_zero
import Theorems.hex_1a.hex_09.Thm_ThreeSum_OneHotMask_extend_fin
import Theorems.hex_56.hex_8b.Thm_ThreeSum_OneHotMask_mem_natPositions
import Theorems.hex_aa.hex_e4.Thm_ThreeSum_QueryCoordinates_mem_positions
import Theorems.hex_70.hex_14.Thm_ThreeSum_QueryCoordinates_missingSets_length
import Theorems.hex_83.hex_eb.Thm_ThreeSum_QueryCoordinates_positions_length
import Theorems.hex_0c.hex_1a.Thm_ThreeSum_QueryCoordinates_positions_toFinset
import Theorems.hex_ad.hex_f9.Thm_ThreeSum_QueryCoordinates_positions_zero
import Theorems.hex_99.hex_5d.Thm_ThreeSum_QueryCoordinates_selectedPowers_length
import Theorems.hex_61.hex_97.Thm_ThreeSum_QueryCoordinates_selectedPowers_sum
import Theorems.hex_0e.hex_42.Thm_ThreeSum_QueryCoordinates_selectedPowers_zero
import Theorems.hex_f9.hex_88.Thm_ThreeSum_QueryCoordinates_setLayer_length
import Theorems.hex_a9.hex_64.Thm_ThreeSum_QueryCoordinates_total_weights
import Theorems.hex_82.hex_09.Thm_ThreeSum_ReportingHostPairSegments_leftMasks_length
import Theorems.hex_ad.hex_3d.Thm_ThreeSum_ReportingHostPairSegments_program_meets
import Theorems.hex_b6.hex_6c.Thm_ThreeSum_ReportingHostPairSegments_rightMasks_length
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets
import Definitions.hex_0d.hex_b1.Def_WeightedCache3SUM_Alias_e67693721710fb34
import Theorems.hex_7a.hex_27.Thm_ThreeSum_ReportingHostSuffix_liftSet_card
import Theorems.hex_8f.hex_93.Thm_ThreeSum_ReportingHostSuffix_liftSet_empty
import Theorems.hex_68.hex_3e.Thm_ThreeSum_ReportingHostSuffix_mem_lowerSet
import Theorems.hex_fa.hex_6c.Thm_ThreeSum_ReportingHostSuffix_shiftEmbedding_val
import Theorems.hex_da.hex_56.Thm_ThreeSum_SignedLeaf_mem_explicitMissing
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_b1.hex_fb.Thm_ThreeSum_SubsetStages_mem_suffix
import Theorems.hex_48.hex_d0.Thm_ThreeSum_SubsetStages_stageValue_all
import Theorems.hex_a5.hex_f5.Thm_ThreeSum_SubsetStages_stageValue_zero
import Theorems.hex_39.hex_0d.Thm_ThreeSum_SubsetStages_suffix_all
import Theorems.hex_2d.hex_8d.Thm_ThreeSum_SubsetStages_suffix_zero
import Theorems.hex_ca.hex_57.Thm_ThreeSum_SubsetTransport_reindex_map
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.Arithmetic.missWeight_zero
attribute [local simp] ThreeSum.BlockEncoding.leftSubset_fromSubsets
attribute [local simp] ThreeSum.BlockEncoding.rightSubset_fromSubsets
attribute [local simp] ThreeSum.BlockEncoding.row_leftSubset
attribute [local simp] ThreeSum.BlockEncoding.row_outputSubset
attribute [local simp] ThreeSum.BlockEncoding.row_rightSubset
attribute [local simp] ThreeSum.BlockIndex.coordEquiv_val
attribute [local simp] ThreeSum.BlockIndex.indexSet_card
attribute [local simp] ThreeSum.BlockIndex.indexSet_subset
attribute [local simp] ThreeSum.BlockIndex.indexSet_union
attribute [local simp] ThreeSum.BlockIndex.index_unindex
attribute [local simp] ThreeSum.BlockIndex.mem_indexSet
attribute [local simp] ThreeSum.BlockIndex.unindex_index
attribute [local simp] ThreeSum.BlockIndexedQuery.prefixIndices_card
attribute [local simp] ThreeSum.BlockMaskLayout.packedMasks_length
attribute [local simp] ThreeSum.BlockMaskLayout.prefixMask_all
attribute [local simp] ThreeSum.BlockMaskLayout.prefixMask_zero
attribute [local simp] ThreeSum.BlockMaskLayout.rawMasks_length
attribute [local simp] ThreeSum.BlockRows.flat_row
attribute [local simp] ThreeSum.BlockRows.mem_flat
attribute [local simp] ThreeSum.BlockRows.mem_join
attribute [local simp] ThreeSum.BlockRows.mem_prefixIndices
attribute [local simp] ThreeSum.BlockRows.mem_row
attribute [local simp] ThreeSum.BlockRows.row_flat
attribute [local simp] ThreeSum.BlockRows.row_inter
attribute [local simp] ThreeSum.BlockRows.row_join
attribute [local simp] ThreeSum.BlockRows.row_sdiff
attribute [local simp] ThreeSum.BlockRows.row_union
attribute [local simp] ThreeSum.BoxStages.mem_prefix
attribute [local simp] ThreeSum.BoxStages.prefix_all
attribute [local simp] ThreeSum.BoxStages.prefix_zero
attribute [local simp] ThreeSum.BoxStages.stageValue_all
attribute [local simp] ThreeSum.BoxStages.stageValue_zero
attribute [local simp] ThreeSum.ExplicitLayers.leaves_length
attribute [local simp] ThreeSum.ExplicitLayers.missing_length
attribute [local simp] ThreeSum.ExplicitLayers.valueSum_zero
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.LightBoxSum.partialSum_length
attribute [local simp] ThreeSum.LightLeafSum.partialSum_length
attribute [local simp] ThreeSum.LightReportingFilter.mem_selected
attribute [local simp] ThreeSum.LightReportingFilter.selected_zero
attribute [local simp] ThreeSum.LightReportingSuffixLower.scanMask_all
attribute [local simp] ThreeSum.LightReportingSuffixLower.scanMask_zero
attribute [local simp] ThreeSum.LightReportingSuffixSum.partialSum_length
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_length
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_zero
attribute [local simp] ThreeSum.LightWeightedEnumeration.output_length
attribute [local simp] ThreeSum.LightWeightedEnumeration.output_zero
attribute [local simp] ThreeSum.LightWeightedEnumeration.total_succ
attribute [local simp] ThreeSum.LightWeightedEnumeration.total_zero
attribute [local simp] ThreeSum.MaskDifference.subsetMask_empty
attribute [local simp] ThreeSum.MaskUnion.scanSet_all
attribute [local simp] ThreeSum.MaskUnion.scanSet_zero
attribute [local simp] ThreeSum.OneHotMask.extend_fin
attribute [local simp] ThreeSum.OneHotMask.mem_natPositions
attribute [local simp] ThreeSum.QueryCoordinates.mem_positions
attribute [local simp] ThreeSum.QueryCoordinates.missingSets_length
attribute [local simp] ThreeSum.QueryCoordinates.positions_length
attribute [local simp] ThreeSum.QueryCoordinates.positions_toFinset
attribute [local simp] ThreeSum.QueryCoordinates.positions_zero
attribute [local simp] ThreeSum.QueryCoordinates.selectedPowers_length
attribute [local simp] ThreeSum.QueryCoordinates.selectedPowers_sum
attribute [local simp] ThreeSum.QueryCoordinates.selectedPowers_zero
attribute [local simp] ThreeSum.QueryCoordinates.setLayer_length
attribute [local simp] ThreeSum.QueryCoordinates.total_weights
attribute [local simp] ThreeSum.ReportingHostPairSegments.leftMasks_length
attribute [local simp] ThreeSum.ReportingHostPairSegments.rightMasks_length
attribute [local simp] ThreeSum.ReportingHostSuffix.liftSet_card
attribute [local simp] ThreeSum.ReportingHostSuffix.liftSet_empty
attribute [local simp] ThreeSum.ReportingHostSuffix.mem_lowerSet
attribute [local simp] ThreeSum.ReportingHostSuffix.shiftEmbedding_val
attribute [local simp] ThreeSum.SignedLeaf.mem_explicitMissing
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.SubsetStages.mem_suffix
attribute [local simp] ThreeSum.SubsetStages.stageValue_all
attribute [local simp] ThreeSum.SubsetStages.stageValue_zero
attribute [local simp] ThreeSum.SubsetStages.suffix_all
attribute [local simp] ThreeSum.SubsetStages.suffix_zero
attribute [local simp] ThreeSum.SubsetTransport.reindex_map
set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingCatalogLevel
open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixOrder LightReportingPrefixCatalog LightReportingSuffixCatalog
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace ThreeSum.LightReportingCatalogLevel
theorem _root_.solution {μ : ℕ → ℤ}
    {h J k t baseL baseR boxCut boxBase indexBase ptrBase inL inR n dst selected maskBase work depth : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ) (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pres : ℕ → List (Finset (Fin (512 * h)))) (hk : k ≤ J) (hp : ∀ i < n, ValidPrefix w.2.2 k (pres i))
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣ (a w.1 % pMod + lift w.2.1 * pMod + shift) - globalKey w.2.2)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdataL : baseL + (width h J + 1) * downsetCap (width h J) (sourceCut h J) ≤ dst)
    (hdataR : baseR + (width h J + 1) * downsetCap (width h J) (sourceCut h J) ≤ dst)
    (hindex : indexBase + count h k ≤ dst) (hptr : ptrBase + count h k ≤ dst)
    (hboxesEnd : boxBase + count h k * stride (suffixStage J (512 * h) k) boxCut ≤ dst) (hinL : inL + n ≤ dst)
    (hinR : inR + n ≤ dst) (hdst : dst + n ≤ selected) (hselected : selected + n ≤ maskBase)
    (hmasks : maskBase + LightSparseQuery.queryItems (residualSize h J k) t ≤ work)
    (hspace : work + 1 + tableSize (width h J) + (width h J + 1) ≤ lim.space)
    (hpowSpace : work + (2 * width h J + 2) ≤ lim.space)
    (hemodSpace :
      work + (Nat.log 2 (LightReportingCatalogLookup.valueBound (width h J) (count h k) + 1) + 2) ≤ lim.space)
    (hword : (((width h J + 1) * 2 ^ (width h J + 1) : ℕ) : ℤ) ≤ lim.word)
    (hlookupWord : (LightReportingCatalogLookup.word (width h J) (count h k) : ℤ) ≤ lim.word)
    (hvalueWord :
      (LightSparseQuery.magnitudeBound (suffixStage J (512 * h) k) (suffixStage J (512 * h) k) (residualSize h J k) t
            B.card C.card :
          ℤ) ≤
        lim.word)
    (ht : t ≤ residualSize h J k + 1) (hboxCut : boxCut ≤ residualSize h J k) (hflags : residualSize h J k - t ≤ boxCut)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J) (leftSource pMod B b w.2.2) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J) (rightSource pMod shift C c w.2.2) (width h J))
    (hindexData :
      ∃ S : List ℤ,
        Seg μ indexBase S ∧
          S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J k) (count h k)) ∧
            S.Pairwise (· ≤ ·))
    (hptrs :
      SegN μ ptrBase (List.ofFn fun i : Fin (count h k) => boxBase + i.val * stride (suffixStage J (512 * h) k) boxCut))
    (hboxes :
      ∀ i < count h k,
        LightBoxStages.StoredThrough μ (boxBase + i * stride (suffixStage J (512 * h) k) boxCut) boxCut
          (leafWeight (block_fit hk) (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
            (suffixStage J (512 * h) k) (preL h J k i) (preR h J k i))
          (suffixStage J (512 * h) k))
    (hreadL : ∀ i < n, μ (inL + i) = (subsetMask (leftPrefix k (prefixRows (J := J) (pres i))) : ℤ))
    (hreadR : ∀ i < n, μ (inR + i) = (subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (pres i))) : ℤ))
    (hd : depth + 2 * width h J + 14 ≤ lim.depth) :
    Meets lim program 38 depth
      [width h J, sourceCut h J, suffixStage J (512 * h) k, k * h, k * h, suffixStage J (512 * h) k, k * (512 * h),
        residualSize h J k, subsetMask (querySet k (outputRows w.2.2)), t, baseL, baseR, boxCut, indexBase, ptrBase,
        count h k, inL, inR, n, dst, maskBase, work, selected]
      μ (time h J k t n)
      (fun r μ' =>
        let counts := fun i => prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k (pres i)
        r = ((LightReportingFilter.selected counts n).length : ℤ) ∧
          SegN μ' selected (LightReportingFilter.selected counts n) ∧
            SegN μ' dst (List.ofFn fun i : Fin n => counts i.val) ∧ Kept μ μ' dst) :=
  by
  let counts := fun i => prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k (pres i)
  have hcountWord (i : ℕ) (hi : i < n) : (counts i : ℤ) ≤ lim.word :=
    ReportingHostSuffixValueBounds.prefix_count_le_word pMod shift A B C a b c w (pres i) hk (hp i hi) hkey hvalueWord
  apply Meets.of_body (p := 38) (by rfl : program[38]? = some (body 36 37))
  unfold body time
  have hb :=
    (LightReportingCatalogBatch.program_meets (depth := depth + 1) (μ := μ) (inL := inL) (inR := inR) (n := n) (dst :=
          dst) (maskBase := maskBase) (work := work) pMod shift A B C a b c w pres hk hp hkey hw hdataL hdataR hindex
          hptr hboxesEnd hinL hinR (by omega) hmasks hspace hpowSpace hemodSpace hword hlookupWord hvalueWord ht hboxCut
          hflags hstoredL hstoredR hindexData hptrs hboxes hreadL hreadR (by omega)).append
      suffix
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    first
    | refine _root_.Light.Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen hb ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, LightReportingCatalogBatch.time,
            LightReportingFilter.time]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [LightReportingCatalogBatch.time, LightReportingFilter.time] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, LightReportingCatalogBatch.time,
            LightReportingFilter.time] <;> omega)
    on_goal -1 => (rintro ret μ₁ ⟨hcounts, hkeepBatch⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  have hreads (i : ℕ) (hi : i < n) : μ₁ (dst + i) = (counts i : ℤ) :=
    by
    have hs := hcounts.getElem (i := i) (by simpa only [List.length_ofFn] using hi)
    simpa only [List.getElem_ofFn] using hs
  have hf :=
    LightReportingFilter.meets (P := program) (p := 37) (d := depth + 1) (μ := μ₁) (src := dst) (dst := selected) (n :=
      n) counts rfl hw (by omega) (by omega) (Or.inl hdst) hcountWord hreads
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    first
    | refine _root_.Light.Ends.callToThen (hf _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen hf ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, LightReportingCatalogBatch.time,
            LightReportingFilter.time]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [LightReportingCatalogBatch.time, LightReportingFilter.time] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, LightReportingCatalogBatch.time,
            LightReportingFilter.time] <;> omega)
    on_goal -1 =>
      (rintro found μ₂ ⟨hfound, hselectedOut, hkeepFilter⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  refine ⟨hfound, hselectedOut, ?_, ?_⟩
  · exact hcounts.of_sameOutside hkeepFilter (Or.inl (by simpa using hdst))
  · intro i hi
    exact (hkeepFilter i (Or.inl (by omega))).trans (hkeepBatch i ⟨by omega, Or.inl hi⟩)
end ThreeSum.LightReportingCatalogLevel
