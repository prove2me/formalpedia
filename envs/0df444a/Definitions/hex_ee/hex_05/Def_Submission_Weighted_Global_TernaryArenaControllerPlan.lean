-- Prove2me | Definitions.hex_ee.hex_05.Def_Submission_Weighted_Global_TernaryArenaControllerPlan
-- name    : Submission_Weighted_Global_TernaryArenaControllerPlan
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-03T23:21:48.381927+00:00
-- url     : https://prove2.me/theorems/ee05a0e9-5b15-40ef-b5f9-cc131ec1fc4d
-- title:
--   Ternary Arena Controller Plan
-- statement:
--   Definitions and structural lemmas for Ternary Arena Controller Plan, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaControllerPlan.lean

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_61.hex_88.Def_Submission_Weighted_Global_TernaryArenaControllerCore
import Definitions.hex_57.hex_b3.Def_Submission_Weighted_Global_LightTernaryFullController
import Theorems.hex_49.hex_5f.Thm_Light_Ends_next
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_76.hex_e2.Thm_P2M_ThreeSum_TernaryCoverRegularity_mapEdge_symm__4d2d267acd4d
import Theorems.hex_21.hex_52.Thm_P2M_ThreeSum_TernaryCoverRegularity_reindex_symm__dc387cbb7851
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
import Theorems.hex_14.hex_8d.Thm_ThreeSum_BlockCoefficientRows_mapRow_fin
import Theorems.hex_82.hex_48.Thm_ThreeSum_BlockCoefficientRows_occurrenceIndices_fin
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
import Theorems.hex_b6.hex_2e.Thm_ThreeSum_CyclicFold_asPolynomial_replicate_zero
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_4d.hex_f7.Thm_ThreeSum_Karatsuba_asPolynomial_coeff
import Theorems.hex_6e.hex_a8.Thm_ThreeSum_Karatsuba_asPolynomial_minus
import Theorems.hex_6f.hex_17.Thm_ThreeSum_Karatsuba_asPolynomial_negate
import Theorems.hex_01.hex_44.Thm_ThreeSum_Karatsuba_asPolynomial_plus
import Theorems.hex_23.hex_78.Thm_ThreeSum_Karatsuba_asPolynomial_shift
import Theorems.hex_40.hex_fc.Thm_ThreeSum_Karatsuba_length_minus
import Theorems.hex_d7.hex_80.Thm_ThreeSum_Karatsuba_length_negate
import Theorems.hex_ef.hex_4f.Thm_ThreeSum_Karatsuba_length_plus
import Theorems.hex_ec.hex_24.Thm_ThreeSum_Karatsuba_length_shift
import Theorems.hex_bc.hex_9d.Thm_ThreeSum_Karatsuba_minus_getD
import Theorems.hex_ee.hex_36.Thm_ThreeSum_Karatsuba_plus_getD
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_19.hex_4b.Thm_ThreeSum_LightCacheEnumeration_output_length
import Theorems.hex_6c.hex_61.Thm_ThreeSum_LightCacheEnumeration_output_zero
import Theorems.hex_12.hex_80.Thm_ThreeSum_LightColoredTwoSum_flag_zero
import Theorems.hex_81.hex_cf.Thm_ThreeSum_LightDeletedTwoSum_flag_zero
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Theorems.hex_ba.hex_e2.Thm_ThreeSum_LightKaratsuba_window_sub
import Theorems.hex_6e.hex_38.Thm_ThreeSum_LightMomentDeterminant_eval_prodCircuits
import Theorems.hex_93.hex_d5.Thm_ThreeSum_LightMomentDeterminant_eval_sumCircuits
import Theorems.hex_19.hex_2b.Thm_ThreeSum_LightOriginalBucketFilter_bad_zero
import Theorems.hex_09.hex_41.Thm_ThreeSum_LightOriginalBucketFilter_good_zero
import Theorems.hex_3a.hex_27.Thm_ThreeSum_LightOriginalCollisionCleanup_program_length
import Theorems.hex_61.hex_71.Thm_ThreeSum_LightOriginalCollisionScore_program_length
import Theorems.hex_bf.hex_62.Thm_ThreeSum_LightPolynomialCoefficient_raw_zero
import Theorems.hex_2c.hex_2e.Thm_ThreeSum_LightStoredSpan_program_length
import Theorems.hex_bf.hex_8a.Thm_ThreeSum_LightSubsetEnumeration_output_length
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
import Theorems.hex_6d.hex_b9.Thm_ThreeSum_LightTernaryBankAssembly_program_length
import Theorems.hex_3a.hex_2c.Thm_ThreeSum_LightTernaryBankStages_program_length
import Theorems.hex_c1.hex_fc.Thm_ThreeSum_LightTernaryCountFrontend_main
import Theorems.hex_79.hex_23.Thm_ThreeSum_LightTernaryCountFrontend_prepared
import Theorems.hex_88.hex_ec.Thm_ThreeSum_LightTernaryCountFrontend_program_length
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_b6.hex_7d.Thm_ThreeSum_LightTernaryCountFrontend_rows
import Theorems.hex_95.hex_8f.Thm_ThreeSum_LightTernaryEnumeration_output_length
import Theorems.hex_da.hex_6e.Thm_ThreeSum_LightTernaryEnumeration_output_zero
import Theorems.hex_5a.hex_2a.Thm_ThreeSum_LightTernaryEulerMemo_Ready_next
import Theorems.hex_7d.hex_6e.Thm_ThreeSum_LightTernaryEulerScan_Stored_next
import Theorems.hex_99.hex_36.Thm_ThreeSum_LightTernaryFrozenQuery_queryTime_zero
import Theorems.hex_fc.hex_22.Thm_ThreeSum_LightTernaryGroupedBanks_program_length
import Theorems.hex_61.hex_fd.Thm_ThreeSum_LightTernaryMomentChannelStep_callArgs_cost
import Theorems.hex_e0.hex_02.Thm_ThreeSum_LightTernaryNearEnumeration_branchOutput_length
import Theorems.hex_be.hex_2c.Thm_ThreeSum_LightTernaryNearEnumeration_output_length
import Theorems.hex_0e.hex_00.Thm_ThreeSum_LightTernaryNearPair_program_length
import Theorems.hex_f1.hex_63.Thm_ThreeSum_LightTernaryNearSetup_program_length
import Theorems.hex_fb.hex_45.Thm_ThreeSum_LightTernaryPairedPotential_program_digit
import Theorems.hex_73.hex_80.Thm_ThreeSum_LightTernaryPairedPotential_program_divide
import Theorems.hex_4c.hex_ec.Thm_ThreeSum_LightTernaryPairedPotential_program_main
import Theorems.hex_89.hex_ce.Thm_ThreeSum_LightTernaryPairedPotential_program_polynomial
import Theorems.hex_09.hex_e6.Thm_ThreeSum_LightTernaryPairedPotential_program_powers
import Theorems.hex_3b.hex_18.Thm_ThreeSum_LightTernaryPairedPotential_program_row
import Theorems.hex_88.hex_bf.Thm_ThreeSum_LightTernaryPreparedWanted_program_length
import Theorems.hex_aa.hex_82.Thm_ThreeSum_LightTernaryRequesterMatrix_program_length
import Theorems.hex_e5.hex_d1.Thm_ThreeSum_LightTernaryRowSelector_pick_le
import Theorems.hex_f7.hex_e1.Thm_ThreeSum_LightTernaryRowSelector_pick_pos_iff
import Theorems.hex_6d.hex_63.Thm_ThreeSum_LightTernarySourceCountHost_args_length
import Theorems.hex_66.hex_6e.Thm_ThreeSum_LightTernarySourceCountHost_callArgs_cost
import Theorems.hex_d4.hex_37.Thm_ThreeSum_LightTernarySourceCountHost_libraries_length
import Theorems.hex_13.hex_dd.Thm_ThreeSum_LightTernarySourceCountHost_program_length
import Theorems.hex_b4.hex_82.Thm_ThreeSum_LightTernarySourceCountHost_sourceArgs_length
import Theorems.hex_a0.hex_ee.Thm_ThreeSum_LightTernarySourceCountHost_source_length
import Theorems.hex_b5.hex_d8.Thm_ThreeSum_LightTernarySourceCountHost_sources_length
import Theorems.hex_f3.hex_f8.Thm_ThreeSum_LightTernaryWantedQuery_program_length
import Theorems.hex_4d.hex_05.Thm_ThreeSum_LightTernaryWantedRows_program_length
import Theorems.hex_2e.hex_aa.Thm_ThreeSum_LightTernaryWeightedHistogram_total_zero
import Theorems.hex_f5.hex_9e.Thm_ThreeSum_LightTernaryWeightedSum_sum_zero
import Theorems.hex_55.hex_10.Thm_ThreeSum_LightWeightedBankAssembly_program_length
import Theorems.hex_c9.hex_95.Thm_ThreeSum_LightWeightedBankStages_program_length
import Theorems.hex_44.hex_38.Thm_ThreeSum_LightWeightedCountFrontend_main
import Theorems.hex_7e.hex_01.Thm_ThreeSum_LightWeightedCountFrontend_prepared
import Theorems.hex_2f.hex_44.Thm_ThreeSum_LightWeightedCountFrontend_program_length
import Theorems.hex_32.hex_39.Thm_ThreeSum_LightWeightedCountFrontend_row
import Theorems.hex_3a.hex_dc.Thm_ThreeSum_LightWeightedCountFrontend_rows
import Theorems.hex_5e.hex_39.Thm_ThreeSum_LightWeightedFrozenQuery_queryTime_zero
import Theorems.hex_e9.hex_26.Thm_ThreeSum_LightWeightedGlobalSeedController_program_length
import Theorems.hex_a6.hex_7b.Thm_ThreeSum_LightWeightedGlobalSeedScore_libraries_length
import Theorems.hex_78.hex_62.Thm_ThreeSum_LightWeightedGlobalSeedScore_program_length
import Theorems.hex_5b.hex_0f.Thm_ThreeSum_LightWeightedGlobalSeedScore_spanAppend_length
import Theorems.hex_07.hex_b2.Thm_ThreeSum_LightWeightedGlobalSeedScore_wanted_length
import Theorems.hex_99.hex_50.Thm_ThreeSum_LightWeightedGlobalSeedScore_withCollision_length
import Theorems.hex_86.hex_f9.Thm_ThreeSum_LightWeightedGlobalSeedScore_withDivision_length
import Theorems.hex_a6.hex_ad.Thm_ThreeSum_LightWeightedGlobalSeedScore_withWanted_length
import Theorems.hex_a0.hex_b8.Thm_ThreeSum_LightWeightedGlobalTensorDriver_channelLibraries_length
import Theorems.hex_51.hex_96.Thm_ThreeSum_LightWeightedGlobalTensorDriver_potentialLibraries_length
import Theorems.hex_ae.hex_37.Thm_ThreeSum_LightWeightedGlobalTensorDriver_program_length
import Theorems.hex_7f.hex_79.Thm_ThreeSum_LightWeightedGlobalTensorDriver_program_main
import Theorems.hex_e2.hex_c2.Thm_ThreeSum_LightWeightedGlobalTensorDriver_quadLibraries_length
import Theorems.hex_43.hex_6b.Thm_ThreeSum_LightWeightedGlobalTensorHeader_args_cost
import Theorems.hex_45.hex_fb.Thm_ThreeSum_LightWeightedGroupedBanks_program_length
import Theorems.hex_ec.hex_34.Thm_ThreeSum_LightWeightedNearEnumeration_branchOutput_length
import Theorems.hex_61.hex_4f.Thm_ThreeSum_LightWeightedNearEnumeration_output_length
import Theorems.hex_7a.hex_a3.Thm_ThreeSum_LightWeightedNearPair_program_length
import Theorems.hex_5f.hex_64.Thm_ThreeSum_LightWeightedNearSetup_program_length
import Theorems.hex_6c.hex_91.Thm_ThreeSum_LightWeightedPreparedWanted_program_length
import Theorems.hex_72.hex_15.Thm_ThreeSum_LightWeightedSourceCountHost_args_length
import Theorems.hex_f3.hex_9c.Thm_ThreeSum_LightWeightedSourceCountHost_callArgs_cost
import Theorems.hex_65.hex_c4.Thm_ThreeSum_LightWeightedSourceCountHost_libraries_length
import Theorems.hex_02.hex_46.Thm_ThreeSum_LightWeightedSourceCountHost_program_length
import Theorems.hex_38.hex_a5.Thm_ThreeSum_LightWeightedSourceCountHost_sourceArgs_length
import Theorems.hex_c0.hex_02.Thm_ThreeSum_LightWeightedSourceCountHost_source_length
import Theorems.hex_9a.hex_82.Thm_ThreeSum_LightWeightedSourceCountHost_sources_length
import Theorems.hex_59.hex_b7.Thm_ThreeSum_LightWeightedWantedQuery_program_length
import Theorems.hex_ea.hex_a4.Thm_ThreeSum_LightWeightedWantedRows_program_length
import Theorems.hex_1a.hex_09.Thm_ThreeSum_OneHotMask_extend_fin
import Theorems.hex_56.hex_8b.Thm_ThreeSum_OneHotMask_mem_natPositions
import Theorems.hex_c9.hex_7d.Thm_ThreeSum_SourceBuckets_offset_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_1e.hex_74.Thm_ThreeSum_Switch_mem_candidates
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_a5.hex_07.Thm_ThreeSum_TernaryBankEnumeration_wordList_length
import Theorems.hex_42.hex_be.Thm_ThreeSum_TernaryBankEnumeration_wordList_sum
import Theorems.hex_06.hex_2e.Thm_ThreeSum_TernaryBankStageModel_forwardStage_zero
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_5e.hex_f7.Thm_ThreeSum_TernaryCoverRegularity_left_mapEdge
import Theorems.hex_cd.hex_34.Thm_ThreeSum_TernaryCoverRegularity_left_swapEdge
import Theorems.hex_90.hex_54.Thm_ThreeSum_TernaryCoverRegularity_mapEdge_symm
import Theorems.hex_e2.hex_12.Thm_ThreeSum_TernaryCoverRegularity_output_mapEdge
import Theorems.hex_e8.hex_07.Thm_ThreeSum_TernaryCoverRegularity_reindex_symm
import Theorems.hex_d6.hex_19.Thm_ThreeSum_TernaryCoverRegularity_right_mapEdge
import Theorems.hex_cd.hex_a1.Thm_ThreeSum_TernaryCoverRegularity_right_swapEdge
import Theorems.hex_d8.hex_c4.Thm_ThreeSum_TernaryCoverRegularity_swapEdge_swapEdge
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_16.hex_60.Thm_ThreeSum_TernaryFrozenQueryStages_coords_zero
import Theorems.hex_0a.hex_61.Thm_ThreeSum_TernaryFrozenQueryStages_stageValue_zero
import Theorems.hex_3f.hex_0d.Thm_ThreeSum_TernaryNearEnumeration_codes_length
import Theorems.hex_f0.hex_1f.Thm_ThreeSum_TernaryNearEnumeration_mem_digits
import Theorems.hex_f7.hex_b7.Thm_ThreeSum_TernaryPhysicalDigitSpan_flag_menu_iff
import Theorems.hex_a0.hex_d9.Thm_ThreeSum_TernarySignedDigits_carryNat_zero
import Theorems.hex_42.hex_e9.Thm_ThreeSum_TernarySignedReduction_mem_carryCatalog
import Theorems.hex_b0.hex_01.Thm_ThreeSum_TernarySourceExecutionFactory_Seed_finish
import Theorems.hex_66.hex_98.Thm_ThreeSum_TernarySourceHostModel_mem_records
import Theorems.hex_ea.hex_dd.Thm_ThreeSum_TernaryWantedBatchIndex_cells_length
import Theorems.hex_df.hex_35.Thm_ThreeSum_TernaryWantedCanonicalPairs_rowCells_append
import Theorems.hex_0b.hex_d3.Thm_ThreeSum_TernaryWantedCanonicalPairs_rowCells_length
import Theorems.hex_33.hex_5b.Thm_ThreeSum_TernaryWantedCanonicalPairs_wantedCodes_length
import Theorems.hex_13.hex_01.Thm_ThreeSum_TernaryWantedCanonical_wantedCodes_length
import Theorems.hex_1b.hex_ee.Thm_ThreeSum_TernaryWantedLittleEndian_wantedCodes_length
import Theorems.hex_d7.hex_36.Thm_ThreeSum_TernaryWantedRadix_mem_localBucket
import Theorems.hex_19.hex_7f.Thm_ThreeSum_TernaryWeightChannels_leftMoment_eval
import Theorems.hex_42.hex_20.Thm_ThreeSum_TernaryWeightChannels_powerCircuit_eval
import Theorems.hex_f3.hex_a6.Thm_ThreeSum_TernaryWeightChannels_rightMoment_eval
import Theorems.hex_b3.hex_98.Thm_ThreeSum_TernaryWeightChannels_scalarPower_eval
import Theorems.hex_6b.hex_a9.Thm_ThreeSum_WantedPairs_count_zero
import Theorems.hex_c2.hex_01.Thm_ThreeSum_WantedPairs_pairs_zero
import Theorems.hex_63.hex_8d.Thm_ThreeSum_WeightedAddresses_codes_length
import Theorems.hex_b6.hex_11.Thm_ThreeSum_WeightedBankEnumeration_mem_bank
import Theorems.hex_b6.hex_c9.Thm_ThreeSum_WeightedBankEnumeration_wordList_cost
import Theorems.hex_e0.hex_1f.Thm_ThreeSum_WeightedBankEnumeration_wordList_length
import Theorems.hex_b6.hex_1d.Thm_ThreeSum_WeightedBankStageModel_forwardStage_zero
import Theorems.hex_29.hex_ee.Thm_ThreeSum_WeightedEnumeration_digitCost_one
import Theorems.hex_f4.hex_d2.Thm_ThreeSum_WeightedEnumeration_digitCost_two
import Theorems.hex_82.hex_5e.Thm_ThreeSum_WeightedEnumeration_digitCost_zero
import Theorems.hex_46.hex_e5.Thm_ThreeSum_WeightedEnumeration_mem_digits
import Theorems.hex_32.hex_ad.Thm_ThreeSum_WeightedFrontendResources_plan
import Theorems.hex_37.hex_6c.Thm_ThreeSum_WeightedFrontendResources_resources
import Theorems.hex_03.hex_ac.Thm_ThreeSum_WeightedFrontendResources_sourceConfig_config
import Theorems.hex_f0.hex_38.Thm_ThreeSum_WeightedGlobalArenaControllerCore_candidate_guard
import Theorems.hex_c0.hex_d4.Thm_ThreeSum_WeightedGlobalArenaControllerCore_flag_bound
import Theorems.hex_0e.hex_a2.Thm_ThreeSum_WeightedGlobalArenaControllerCore_runtime_le
import Theorems.hex_fd.hex_35.Thm_ThreeSum_WeightedGlobalArenaFrontendResources_plan
import Theorems.hex_90.hex_51.Thm_ThreeSum_WeightedGlobalArenaFrontendResources_resources
import Theorems.hex_a6.hex_d6.Thm_ThreeSum_WeightedGlobalArenaGuardTransport_full_guard
import Theorems.hex_25.hex_d4.Thm_ThreeSum_WeightedGlobalArenaGuardTransport_span_guard
import Theorems.hex_e6.hex_a6.Thm_ThreeSum_WeightedGlobalArenaGuardTransport_tensor
import Theorems.hex_8f.hex_ea.Thm_ThreeSum_WeightedGlobalArenaLayout_region_space
import Theorems.hex_0c.hex_10.Thm_ThreeSum_WeightedGlobalArenaScoreScan_KeepInputs_trans
import Theorems.hex_06.hex_a4.Thm_ThreeSum_WeightedGlobalArenaScoreScan_done_keep
import Theorems.hex_47.hex_42.Thm_ThreeSum_WeightedGlobalArenaScoreScan_initial
import Theorems.hex_37.hex_7d.Thm_ThreeSum_WeightedGlobalArenaScoreScan_next
import Theorems.hex_fd.hex_fe.Thm_ThreeSum_WeightedGlobalArenaScoreScan_reads
import Theorems.hex_66.hex_35.Thm_ThreeSum_WeightedGlobalArenaSourceCountSeed_seed
import Theorems.hex_f1.hex_4a.Thm_ThreeSum_WeightedGlobalArenaSourceSeed_seed
import Theorems.hex_8e.hex_12.Thm_ThreeSum_WeightedGlobalArenaSourceSetup_setup_left_input
import Theorems.hex_2d.hex_44.Thm_ThreeSum_WeightedGlobalArenaSourceSetup_setup_right_input
import Theorems.hex_90.hex_6f.Thm_ThreeSum_WeightedGlobalBank_mem_bank
import Theorems.hex_3a.hex_15.Thm_ThreeSum_WeightedGlobalBank_mem_nearWords
import Theorems.hex_5a.hex_18.Thm_ThreeSum_WeightedGlobalCountFrontendBudget_prepared_time_sourceConfig
import Theorems.hex_fd.hex_a2.Thm_ThreeSum_WeightedGlobalFrontendResources_plan
import Theorems.hex_c2.hex_ac.Thm_ThreeSum_WeightedGlobalFrontendResources_resources
import Theorems.hex_83.hex_f4.Thm_ThreeSum_WeightedGlobalFrontendResources_sourceConfig_config
import Theorems.hex_b4.hex_af.Thm_ThreeSum_WeightedGlobalGoodOutputCatalog_mapCodes_length
import Theorems.hex_7a.hex_ff.Thm_ThreeSum_WeightedGlobalGoodOutputCatalog_mem_records
import Theorems.hex_be.hex_dc.Thm_ThreeSum_WeightedGlobalGoodOutputCatalog_raws_length
import Theorems.hex_18.hex_12.Thm_ThreeSum_WeightedGlobalGoodOutputCatalog_wordCodes_length
import Theorems.hex_b4.hex_63.Thm_ThreeSum_WeightedGlobalNativeBlockPairs_edges_left
import Theorems.hex_ab.hex_40.Thm_ThreeSum_WeightedGlobalNativeBlockPairs_edges_output
import Theorems.hex_81.hex_b8.Thm_ThreeSum_WeightedGlobalNativeBlockPairs_edges_right
import Theorems.hex_4d.hex_9e.Thm_ThreeSum_WeightedGlobalNativePairAccess_mem_pair
import Theorems.hex_ec.hex_33.Thm_ThreeSum_WeightedGlobalTupleDictionaryDecode_equiv_val
import Theorems.hex_65.hex_b6.Thm_ThreeSum_WeightedNearBankEnumeration_mem_nearWords
import Theorems.hex_6c.hex_4b.Thm_ThreeSum_WeightedNearEnumeration_codes_length
import Theorems.hex_be.hex_66.Thm_ThreeSum_WeightedNearEnumeration_mem_digits
import Theorems.hex_4c.hex_c0.Thm_ThreeSum_WeightedSourceCountExecutionFactory_Seed_finish
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] P2M_ThreeSum_TernaryCoverRegularity_mapEdge_symm__4d2d267acd4d
attribute [local simp] P2M_ThreeSum_TernaryCoverRegularity_reindex_symm__dc387cbb7851
attribute [local simp] ThreeSum.Arithmetic.missWeight_zero
attribute [local simp] ThreeSum.BlockCoefficientRows.mapRow_fin
attribute [local simp] ThreeSum.BlockCoefficientRows.occurrenceIndices_fin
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
attribute [local simp] ThreeSum.CyclicFold.asPolynomial_replicate_zero
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_coeff
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_minus
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_negate
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_plus
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_shift
attribute [local simp] ThreeSum.Karatsuba.length_minus
attribute [local simp] ThreeSum.Karatsuba.length_negate
attribute [local simp] ThreeSum.Karatsuba.length_plus
attribute [local simp] ThreeSum.Karatsuba.length_shift
attribute [local simp] ThreeSum.Karatsuba.minus_getD
attribute [local simp] ThreeSum.Karatsuba.plus_getD
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.LightCacheEnumeration.output_length
attribute [local simp] ThreeSum.LightCacheEnumeration.output_zero
attribute [local simp] ThreeSum.LightColoredTwoSum.flag_zero
attribute [local simp] ThreeSum.LightDeletedTwoSum.flag_zero
attribute [local simp] ThreeSum.LightHistogram.count_zero
attribute [local simp] ThreeSum.LightKaratsuba.window_sub
attribute [local simp] ThreeSum.LightMomentDeterminant.eval_prodCircuits
attribute [local simp] ThreeSum.LightMomentDeterminant.eval_sumCircuits
attribute [local simp] ThreeSum.LightOriginalBucketFilter.bad_zero
attribute [local simp] ThreeSum.LightOriginalBucketFilter.good_zero
attribute [local simp] ThreeSum.LightOriginalCollisionCleanup.program_length
attribute [local simp] ThreeSum.LightOriginalCollisionScore.program_length
attribute [local simp] ThreeSum.LightPolynomialCoefficient.raw_zero
attribute [local simp] ThreeSum.LightStoredSpan.program_length
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_length
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_zero
attribute [local simp] ThreeSum.LightTernaryBankAssembly.program_length
attribute [local simp] ThreeSum.LightTernaryBankStages.program_length
attribute [local simp] ThreeSum.LightTernaryCountFrontend.main
attribute [local simp] ThreeSum.LightTernaryCountFrontend.prepared
attribute [local simp] ThreeSum.LightTernaryCountFrontend.program_length
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightTernaryCountFrontend.rows
attribute [local simp] ThreeSum.LightTernaryEnumeration.output_length
attribute [local simp] ThreeSum.LightTernaryEnumeration.output_zero
attribute [local simp] ThreeSum.LightTernaryFrozenQuery.queryTime_zero
attribute [local simp] ThreeSum.LightTernaryGroupedBanks.program_length
attribute [local simp] ThreeSum.LightTernaryMomentChannelStep.callArgs_cost
attribute [local simp] ThreeSum.LightTernaryNearEnumeration.branchOutput_length
attribute [local simp] ThreeSum.LightTernaryNearEnumeration.output_length
attribute [local simp] ThreeSum.LightTernaryNearPair.program_length
attribute [local simp] ThreeSum.LightTernaryNearSetup.program_length
attribute [local simp] ThreeSum.LightTernaryPairedPotential.program_digit
attribute [local simp] ThreeSum.LightTernaryPairedPotential.program_divide
attribute [local simp] ThreeSum.LightTernaryPairedPotential.program_main
attribute [local simp] ThreeSum.LightTernaryPairedPotential.program_polynomial
attribute [local simp] ThreeSum.LightTernaryPairedPotential.program_powers
attribute [local simp] ThreeSum.LightTernaryPairedPotential.program_row
attribute [local simp] ThreeSum.LightTernaryPreparedWanted.program_length
attribute [local simp] ThreeSum.LightTernaryRequesterMatrix.program_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.args_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.callArgs_cost
attribute [local simp] ThreeSum.LightTernarySourceCountHost.libraries_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.program_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.sourceArgs_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.source_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.sources_length
attribute [local simp] ThreeSum.LightTernaryWantedQuery.program_length
attribute [local simp] ThreeSum.LightTernaryWantedRows.program_length
attribute [local simp] ThreeSum.LightTernaryWeightedHistogram.total_zero
attribute [local simp] ThreeSum.LightTernaryWeightedSum.sum_zero
attribute [local simp] ThreeSum.LightWeightedBankAssembly.program_length
attribute [local simp] ThreeSum.LightWeightedBankStages.program_length
attribute [local simp] ThreeSum.LightWeightedCountFrontend.main
attribute [local simp] ThreeSum.LightWeightedCountFrontend.prepared
attribute [local simp] ThreeSum.LightWeightedCountFrontend.program_length
attribute [local simp] ThreeSum.LightWeightedCountFrontend.row
attribute [local simp] ThreeSum.LightWeightedCountFrontend.rows
attribute [local simp] ThreeSum.LightWeightedFrozenQuery.queryTime_zero
attribute [local simp] ThreeSum.LightWeightedGlobalSeedController.program_length
attribute [local simp] ThreeSum.LightWeightedGlobalSeedScore.libraries_length
attribute [local simp] ThreeSum.LightWeightedGlobalSeedScore.program_length
attribute [local simp] ThreeSum.LightWeightedGlobalSeedScore.spanAppend_length
attribute [local simp] ThreeSum.LightWeightedGlobalSeedScore.wanted_length
attribute [local simp] ThreeSum.LightWeightedGlobalSeedScore.withCollision_length
attribute [local simp] ThreeSum.LightWeightedGlobalSeedScore.withDivision_length
attribute [local simp] ThreeSum.LightWeightedGlobalSeedScore.withWanted_length
attribute [local simp] ThreeSum.LightWeightedGlobalTensorDriver.channelLibraries_length
attribute [local simp] ThreeSum.LightWeightedGlobalTensorDriver.potentialLibraries_length
attribute [local simp] ThreeSum.LightWeightedGlobalTensorDriver.program_length
attribute [local simp] ThreeSum.LightWeightedGlobalTensorDriver.program_main
attribute [local simp] ThreeSum.LightWeightedGlobalTensorDriver.quadLibraries_length
attribute [local simp] ThreeSum.LightWeightedGlobalTensorHeader.args_cost
attribute [local simp] ThreeSum.LightWeightedGroupedBanks.program_length
attribute [local simp] ThreeSum.LightWeightedNearEnumeration.branchOutput_length
attribute [local simp] ThreeSum.LightWeightedNearEnumeration.output_length
attribute [local simp] ThreeSum.LightWeightedNearPair.program_length
attribute [local simp] ThreeSum.LightWeightedNearSetup.program_length
attribute [local simp] ThreeSum.LightWeightedPreparedWanted.program_length
attribute [local simp] ThreeSum.LightWeightedSourceCountHost.args_length
attribute [local simp] ThreeSum.LightWeightedSourceCountHost.callArgs_cost
attribute [local simp] ThreeSum.LightWeightedSourceCountHost.libraries_length
attribute [local simp] ThreeSum.LightWeightedSourceCountHost.program_length
attribute [local simp] ThreeSum.LightWeightedSourceCountHost.sourceArgs_length
attribute [local simp] ThreeSum.LightWeightedSourceCountHost.source_length
attribute [local simp] ThreeSum.LightWeightedSourceCountHost.sources_length
attribute [local simp] ThreeSum.LightWeightedWantedQuery.program_length
attribute [local simp] ThreeSum.LightWeightedWantedRows.program_length
attribute [local simp] ThreeSum.OneHotMask.extend_fin
attribute [local simp] ThreeSum.OneHotMask.mem_natPositions
attribute [local simp] ThreeSum.SourceBuckets.offset_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.Switch.mem_candidates
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_length
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_sum
attribute [local simp] ThreeSum.TernaryBankStageModel.forwardStage_zero
attribute [local simp] ThreeSum.TernaryCoverRegularity.left_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.left_swapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.mapEdge_symm
attribute [local simp] ThreeSum.TernaryCoverRegularity.output_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.reindex_symm
attribute [local simp] ThreeSum.TernaryCoverRegularity.right_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.right_swapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.swapEdge_swapEdge
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] ThreeSum.TernaryFrozenQueryStages.coords_zero
attribute [local simp] ThreeSum.TernaryFrozenQueryStages.stageValue_zero
attribute [local simp] ThreeSum.TernaryNearEnumeration.codes_length
attribute [local simp] ThreeSum.TernaryNearEnumeration.mem_digits
attribute [local simp] ThreeSum.TernaryPhysicalDigitSpan.flag_menu_iff
attribute [local simp] ThreeSum.TernarySignedDigits.carryNat_zero
attribute [local simp] ThreeSum.TernarySignedReduction.mem_carryCatalog
attribute [local simp] ThreeSum.TernarySourceHostModel.mem_records
attribute [local simp] ThreeSum.TernaryWantedBatchIndex.cells_length
attribute [local simp] ThreeSum.TernaryWantedCanonical.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.rowCells_append
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.rowCells_length
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedLittleEndian.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedRadix.mem_localBucket
attribute [local simp] ThreeSum.TernaryWeightChannels.leftMoment_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.powerCircuit_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.rightMoment_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.scalarPower_eval
attribute [local simp] ThreeSum.WantedPairs.count_zero
attribute [local simp] ThreeSum.WantedPairs.pairs_zero
attribute [local simp] ThreeSum.WeightedAddresses.codes_length
attribute [local simp] ThreeSum.WeightedBankEnumeration.mem_bank
attribute [local simp] ThreeSum.WeightedBankEnumeration.wordList_cost
attribute [local simp] ThreeSum.WeightedBankEnumeration.wordList_length
attribute [local simp] ThreeSum.WeightedBankStageModel.forwardStage_zero
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_one
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_two
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_zero
attribute [local simp] ThreeSum.WeightedEnumeration.mem_digits
attribute [local simp] ThreeSum.WeightedFrontendResources.sourceConfig_config
attribute [local simp] ThreeSum.WeightedGlobalArenaSourceSetup.setup_left_input
attribute [local simp] ThreeSum.WeightedGlobalArenaSourceSetup.setup_right_input
attribute [local simp] ThreeSum.WeightedGlobalBank.mem_bank
attribute [local simp] ThreeSum.WeightedGlobalBank.mem_nearWords
attribute [local simp] ThreeSum.WeightedGlobalCountFrontendBudget.prepared_time_sourceConfig
attribute [local simp] ThreeSum.WeightedGlobalFrontendResources.sourceConfig_config
attribute [local simp] ThreeSum.WeightedGlobalGoodOutputCatalog.mapCodes_length
attribute [local simp] ThreeSum.WeightedGlobalGoodOutputCatalog.mem_records
attribute [local simp] ThreeSum.WeightedGlobalGoodOutputCatalog.raws_length
attribute [local simp] ThreeSum.WeightedGlobalGoodOutputCatalog.wordCodes_length
attribute [local simp] ThreeSum.WeightedGlobalNativeBlockPairs.edges_left
attribute [local simp] ThreeSum.WeightedGlobalNativeBlockPairs.edges_output
attribute [local simp] ThreeSum.WeightedGlobalNativeBlockPairs.edges_right
attribute [local simp] ThreeSum.WeightedGlobalNativePairAccess.mem_pair
attribute [local simp] ThreeSum.WeightedGlobalTupleDictionaryDecode.equiv_val
attribute [local simp] ThreeSum.WeightedNearBankEnumeration.mem_nearWords
attribute [local simp] ThreeSum.WeightedNearEnumeration.codes_length
attribute [local simp] ThreeSum.WeightedNearEnumeration.mem_digits


set_option autoImplicit false
noncomputable section
namespace ThreeSum.WeightedGlobalArenaControllerPlan
open Light LightWeightedGlobalControllerFactory LightWeightedGlobalSeedScoreFactory
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaScoreScan
open WeightedGlobalArenaControllerCore WeightedGlobalArenaLayout
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
set_option maxHeartbeats 5000000
variable {p m F r : ℕ} [Fact p.Prime]
def Replay {A : Inputs} (I : Input) (D : Family (config p r I A 0))
    (K R S i : ℕ) (raws : List ℤ) (words maps : List ℕ) (μ ν : ℕ→ℤ) : Prop :=
  KeepInputs I μ ν ∧
    LightWeightedGlobalSeedScoreFull.Outputs (withSeed (config p r I A 0) i)
      (D.candidate i).data R S raws words maps ν
def Final {A : Inputs} (I : Input) (D : Family (config p r I A 0))
    (K R S i newSpan : ℕ) (raws : List ℤ) (words maps : List ℕ) (μ ν : ℕ→ℤ) : Prop :=
  ∃ξ, Replay I D K R S i raws words maps μ ξ ∧
    SpanDone (withSeed (config p r I A 0) i) (D.candidate i).data newSpan ξ ν
def plan {lim : Limits} {depth K U n positionCap scoreCap dB dC dP tB tC tP : ℕ}
    {maps : Fin F→Weight m p} {τ cap : ℕ} {Q : WeightedGlobalGoodOutputCatalog.Output m}
    {I : Input} {A : Inputs} {D : (seed : ℕ)→Data (config p r I A seed)}
    {μ : ℕ→ℤ} {L R : ℕ→ℕ→ℤ}
    (H : InputsReady (lim := lim) (depth := depth) (K := K) (U := U) (n := n)
      (positionCap := positionCap) maps τ cap Q I A D μ L R)
    (hn : n≤I.capacity) (hspan : A.J*p^(r-1)*p≤I.capacity)
    (hword : (LightTernaryRowSelector.word n scoreCap dB dC dP tB tC tP : ℤ)≤lim.word)
    (hB : ∀i < n, |(family maps τ cap U Q I A D L R).scoreB i|≤scoreCap)
    (hC : ∀i < n, |(family maps τ cap U Q I A D L R).scoreC i|≤scoreCap)
    (hP : ∀i < n, |(family maps τ cap U Q I A D L R).scoreP K i|≤scoreCap)
    (hexist : ∃i < n, LightTernaryRowSelector.Good
      (family maps τ cap U Q I A D L R).flag (family maps τ cap U Q I A D L R).scoreB
      (family maps τ cap U Q I A D L R).scoreC ((family maps τ cap U Q I A D L R).scoreP K)
      dB dC dP tB tC tP i) :
    FullPlan (config p r I A 0) (family maps τ cap U Q I A D L R) lim depth K
      (4^fixedLength m) F n scoreCap dB dC dP tB tC tP (addr I.free I.capacity 8)
      (seedTime (family maps τ cap U Q I A D L R) K (4^fixedLength m) F n
        (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
        (WeightedGlobalGoodOutputCatalog.mapCodes maps τ))
      (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
      (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) μ := by
  let f := family maps τ cap U Q I A D L R
  let chosen := f.pick K n dB dC dP tB tC tP-1
  have hpos : 0 < f.pick K n dB dC dP tB tC tP :=
    (LightTernaryRowSelector.pick_pos_iff _ _).mpr hexist
  have hle : f.pick K n dB dC dP tB tC tP≤n := LightTernaryRowSelector.pick_le _ _
  have hi : chosen < n := by dsimp [chosen]; omega
  have hiC : chosen < I.capacity := hi.trans_le hn
  have G := H.tensor chosen hi
  have B := H.resources chosen hi
  have hs := G.capacity.endSpace
  have hcapacity := G.headerCells
  have hClim : I.capacity≤lim.space := by
    change finish I.free I.capacity≤lim.space at hs
    unfold finish addr slots at hs
    omega
  refine {
    invariant:=Invariant I (values f K) μ
    replay:=Replay I f K (4^fixedLength m) F chosen
      (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
      (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) μ
    finalState:=Final I f K (4^fixedLength m) F chosen (addr I.free I.capacity 8)
      (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
      (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) μ
    spaceWord:=G.wordSpace
    flags:=region_space (by decide) hn hs
    Bscores:=region_space (by decide) hn hs
    Cscores:=region_space (by decide) hn hs
    Pscores:=region_space (by decide) hn hs
    selectorWord:=hword
    length:=B.coordinates.trans hClim
    row:=?_
    depthBound:=by have := B.depth; omega
    initial:=initial I (values f K) μ
    candidate:=?_
    runtime:=fun i hi => runtime_le f K (4^fixedLength m) F n _ _ _ i hi
    nextState:=fun i hi ν ξ h done => next hcapacity (hi.trans_le hn) h done
    reads:=fun ν h => reads h (fun i _ => flag_bound f i) hB hC hP
    existsRow:=hexist
    replayGuard:=?_
    replayState:=?_
    spanGuard:=?_
    finish:=fun ν ξ h hs => ⟨ν,h,hs⟩ }
  · have hm := (H.reads chosen hi).menu
    have hf : I.free≤lim.space := by change finish I.free I.capacity≤lim.space at hs; unfold finish addr slots at hs; omega
    exact (Nat.le_add_right _ (A.J+2)).trans (hm.trans hf)
  · intro i hi ν h
    exact candidate_guard H i hi h.1
  · intro ν h
    exact WeightedGlobalArenaGuardTransport.full_guard maps τ cap Q I A (D chosen) μ ν L R
      (H.reads chosen hi) G B h.1 H.prefixAt H.threshold H.nonempty (H.pairedWord chosen hi)
  · intro ν ξ h done
    exact ⟨h.1.trans (done_keep hiC done.1),done.2⟩
  · intro ν h
    exact WeightedGlobalArenaGuardTransport.span_guard maps τ cap Q I A (D chosen) μ ν L R
      (H.reads chosen hi) G B h.1 H.prefixAt H.threshold H.nonempty (H.pairedWord chosen hi) hspan
end ThreeSum.WeightedGlobalArenaControllerPlan


