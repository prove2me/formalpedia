-- Prove2me | solution 1 for ThreeSum.LightEncodedColorSources.program_meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T17:37:13.629501+00:00
-- url     : https://prove2.me/submissions/9b2ca5e2-25d1-4d73-bf38-230bf36b0b2a

import Definitions.hex_12.hex_ad.Def_Submission_ThreeSum_EncodedColorWantedData
import Definitions.hex_a7.hex_cc.Def_Submission_ThreeSum_EncodedColorCoverData
import Definitions.hex_69.hex_12.Def_Submission_ThreeSum_LightSourceFinitePrepared
import Definitions.hex_52.hex_3d.Def_Submission_ThreeSum_LightEncodedColorSources
import Theorems.hex_c0.hex_4b.Thm_Light_Ends_append
import Theorems.hex_84.hex_c5.Thm_Light_Exec_append
import Theorems.hex_12.hex_bc.Thm_Light_Meets_append
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_1d.hex_2c.Thm_Light_Seg_of_kept
import Theorems.hex_c6.hex_75.Thm_Light_SolvesN_append
import Theorems.hex_83.hex_2c.Thm_Light_SolvesN_meets
import Theorems.hex_43.hex_18.Thm_Light_Solves_append
import Theorems.hex_50.hex_fb.Thm_Light_Solves_meets
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_db.hex_36.Thm_ThreeSumApsp_AbsLe_append
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
import Theorems.hex_bd.hex_9c.Thm_ThreeSum_BandRawA_Stored_append
import Theorems.hex_86.hex_9f.Thm_ThreeSum_BandRawA_Stored_of_kept
import Theorems.hex_26.hex_2a.Thm_ThreeSum_BandRawA_count_zero
import Theorems.hex_1a.hex_32.Thm_ThreeSum_BandRawA_firstRows_zero
import Theorems.hex_2c.hex_3f.Thm_ThreeSum_BandRawA_mem_finiteAIndices
import Theorems.hex_0a.hex_10.Thm_ThreeSum_BandRawA_mem_finiteAllProducts
import Theorems.hex_34.hex_84.Thm_ThreeSum_BandRawA_mem_finiteBandPositions
import Theorems.hex_4c.hex_17.Thm_ThreeSum_BandRawA_mem_finiteOwnerProduct
import Theorems.hex_a9.hex_e3.Thm_ThreeSum_BandWeightedScore_partialScore_zero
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
import Theorems.hex_f0.hex_bc.Thm_ThreeSum_BlockIndexedQuery_prefixIndices_card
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
import Definitions.hex_c0.hex_70.Def_WeightedCache3SUM_Alias_00da40658bb1c003
import Theorems.hex_42.hex_64.Thm_ThreeSum_BlockSourceEncoding_modulus_cast
import Theorems.hex_36.hex_9c.Thm_ThreeSum_BlockSourceFlags_candidateIndices_fin
import Theorems.hex_d1.hex_4e.Thm_ThreeSum_BlockSourceOccurrenceOrder_outputOccurrences_representative
import Theorems.hex_ad.hex_80.Thm_ThreeSum_BoxStages_mem_prefix
import Theorems.hex_b8.hex_6f.Thm_ThreeSum_BoxStages_prefix_all
import Theorems.hex_a1.hex_05.Thm_ThreeSum_BoxStages_prefix_zero
import Theorems.hex_4c.hex_3a.Thm_ThreeSum_BoxStages_stageValue_all
import Theorems.hex_7f.hex_36.Thm_ThreeSum_BoxStages_stageValue_zero
import Theorems.hex_1c.hex_c7.Thm_ThreeSum_ColorClassLists_value_fin
import Theorems.hex_b6.hex_2e.Thm_ThreeSum_CyclicFold_asPolynomial_replicate_zero
import Theorems.hex_ae.hex_cb.Thm_ThreeSum_EncodedColorCoverData_header_end
import Definitions.hex_65.hex_c7.Def_WeightedCache3SUM_Alias_194b5e253aa5025a
import Theorems.hex_c0.hex_f4.Thm_ThreeSum_EncodedColorWantedData_header_le_nextFree
import Theorems.hex_82.hex_d8.Thm_ThreeSum_EncodedColorWantedData_nextFree_read
import Theorems.hex_1d.hex_84.Thm_ThreeSum_EncodedColorWantedData_of_kept
import Theorems.hex_6e.hex_f3.Thm_ThreeSum_ExplicitLayers_leaves_length
import Theorems.hex_44.hex_5d.Thm_ThreeSum_ExplicitLayers_missing_length
import Theorems.hex_35.hex_bc.Thm_ThreeSum_ExplicitLayers_valueSum_zero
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
import Definitions.hex_a9.hex_f0.Def_WeightedCache3SUM_Alias_fe1d986d2522f297
import Definitions.hex_4c.hex_b6.Def_WeightedCache3SUM_Alias_be05f096c8d0157a
import Definitions.hex_da.hex_65.Def_WeightedCache3SUM_Alias_887023f6a62327ec
import Definitions.hex_64.hex_60.Def_WeightedCache3SUM_Alias_66a9a0be433f5f2b
import Definitions.hex_5c.hex_49.Def_WeightedCache3SUM_Alias_f945b0797ad8c830
import Definitions.hex_f8.hex_33.Def_WeightedCache3SUM_Alias_4c62aff33317338c
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_4a.hex_dd.Def_WeightedCache3SUM_Alias_fecb00c51dea7534
import Definitions.hex_ea.hex_56.Def_WeightedCache3SUM_Alias_ee0aafec5c99c3fa
import Definitions.hex_99.hex_09.Def_WeightedCache3SUM_Alias_1109447aa6c56181
import Definitions.hex_84.hex_0f.Def_WeightedCache3SUM_Alias_4321abdf54a97fe0
import Definitions.hex_63.hex_81.Def_WeightedCache3SUM_Alias_3284ee33b9feff11
import Definitions.hex_a7.hex_f1.Def_WeightedCache3SUM_Alias_09621c124e09fb6e
import Definitions.hex_87.hex_c4.Def_WeightedCache3SUM_Alias_0eeb60918c21319a
import Definitions.hex_46.hex_70.Def_WeightedCache3SUM_Alias_f2e191e7f7b92ebc
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Theorems.hex_79.hex_e0.Thm_ThreeSum_LightBlockQuery_meets
import Definitions.hex_f3.hex_f2.Def_WeightedCache3SUM_Alias_0d1a8110a0635644
import Definitions.hex_56.hex_6c.Def_WeightedCache3SUM_Alias_e53bbf83b76e0442
import Theorems.hex_67.hex_c3.Thm_ThreeSum_LightBlockSourceCatalog_Procs_meets
import Definitions.hex_f4.hex_d3.Def_WeightedCache3SUM_Alias_244efc85702348f3
import Definitions.hex_c5.hex_ff.Def_WeightedCache3SUM_Alias_5f0dc31657648884
import Definitions.hex_f9.hex_05.Def_WeightedCache3SUM_Alias_a7dfb79b11046052
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Definitions.hex_85.hex_7b.Def_WeightedCache3SUM_Alias_180c3abfd6d390ad
import Definitions.hex_65.hex_ff.Def_WeightedCache3SUM_Alias_443601c744eb157d
import Theorems.hex_78.hex_19.Thm_ThreeSum_LightBoxSum_partialSum_length
import Definitions.hex_69.hex_b5.Def_WeightedCache3SUM_Alias_84a6d1c69132a490
import Definitions.hex_d9.hex_23.Def_WeightedCache3SUM_Alias_cd0e44d57dc54f82
import Theorems.hex_7d.hex_10.Thm_ThreeSum_LightClassFilter_items_zero
import Definitions.hex_0e.hex_85.Def_WeightedCache3SUM_Alias_98152438e5b788f3
import Definitions.hex_6c.hex_12.Def_WeightedCache3SUM_Alias_ec1db2019105351a
import Definitions.hex_96.hex_55.Def_WeightedCache3SUM_Alias_e24e346b903ae22f
import Definitions.hex_18.hex_ef.Def_WeightedCache3SUM_Alias_1bc522b5c56beb35
import Definitions.hex_b7.hex_82.Def_WeightedCache3SUM_Alias_5d83a00a3f301eb9
import Definitions.hex_6e.hex_dc.Def_WeightedCache3SUM_Alias_f318d8b49c9fc733
import Definitions.hex_82.hex_67.Def_WeightedCache3SUM_Alias_7dc97c785b0d6c4c
import Theorems.hex_b4.hex_18.Thm_ThreeSum_LightCoverKeys_Procs_meets
import Definitions.hex_1c.hex_42.Def_WeightedCache3SUM_Alias_2b9c97c844160a97
import Theorems.hex_55.hex_aa.Thm_ThreeSum_LightCoverSelect_Procs_meets
import Theorems.hex_d4.hex_70.Thm_ThreeSum_LightCoverSelect_meets
import Definitions.hex_db.hex_3a.Def_WeightedCache3SUM_Alias_7c6295bca57f98dc
import Definitions.hex_58.hex_2c.Def_WeightedCache3SUM_Alias_673095557addf664
import Definitions.hex_72.hex_97.Def_WeightedCache3SUM_Alias_f8e3ce9eb3f48862
import Definitions.hex_4f.hex_52.Def_WeightedCache3SUM_Alias_2ae6d2b4167e20c4
import Definitions.hex_2f.hex_7a.Def_WeightedCache3SUM_Alias_31257a44f822c74e
import Theorems.hex_b6.hex_4f.Thm_ThreeSum_LightExplicitSum_meets
import Theorems.hex_5e.hex_85.Thm_ThreeSum_LightGlobalKeys_Procs_meets
import Theorems.hex_2b.hex_67.Thm_ThreeSum_LightHashHistogram_Procs_meets
import Definitions.hex_16.hex_83.Def_WeightedCache3SUM_Alias_35c8db9f38e66e96
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Definitions.hex_70.hex_43.Def_WeightedCache3SUM_Alias_54cf43efc96d8adf
import Theorems.hex_ba.hex_e2.Thm_ThreeSum_LightKaratsuba_window_sub
import Theorems.hex_cf.hex_73.Thm_ThreeSum_LightLeafSum_meets
import Theorems.hex_02.hex_4d.Thm_ThreeSum_LightLeafSum_partialSum_length
import Definitions.hex_d6.hex_e3.Def_WeightedCache3SUM_Alias_9f151fd16c06b1ef
import Definitions.hex_29.hex_36.Def_WeightedCache3SUM_Alias_2311045817689c86
import Definitions.hex_dd.hex_db.Def_WeightedCache3SUM_Alias_d5eaa25d4585cc6b
import Definitions.hex_6a.hex_e1.Def_WeightedCache3SUM_Alias_da105011ac4dcdd4
import Definitions.hex_b9.hex_e2.Def_WeightedCache3SUM_Alias_942628883105a84f
import Definitions.hex_05.hex_9a.Def_WeightedCache3SUM_Alias_8622643736b2cec4
import Definitions.hex_6e.hex_84.Def_WeightedCache3SUM_Alias_04fc0611b78e7896
import Definitions.hex_be.hex_f1.Def_WeightedCache3SUM_Alias_d3fb44062fe6c749
import Definitions.hex_ba.hex_6c.Def_WeightedCache3SUM_Alias_a64b3be7ea8b7b19
import Definitions.hex_af.hex_92.Def_WeightedCache3SUM_Alias_0a77a2090c5d3d77
import Definitions.hex_1b.hex_52.Def_WeightedCache3SUM_Alias_82db098e10427a83
import Definitions.hex_cd.hex_d7.Def_WeightedCache3SUM_Alias_eb65baeba73fd57c
import Definitions.hex_36.hex_a6.Def_WeightedCache3SUM_Alias_3b3552e2795ab46d
import Definitions.hex_2f.hex_6b.Def_WeightedCache3SUM_Alias_e2ad5e59f3af6ab7
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Definitions.hex_16.hex_cc.Def_WeightedCache3SUM_Alias_ed969675cd1be1e3
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_d3.hex_ef.Def_WeightedCache3SUM_Alias_2ab790e73b946b9f
import Definitions.hex_f8.hex_16.Def_WeightedCache3SUM_Alias_c287aeb916bf4368
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Theorems.hex_09.hex_58.Thm_ThreeSum_LightModuloCounts_Procs_meets
import Definitions.hex_a2.hex_95.Def_WeightedCache3SUM_Alias_03cdb09d18890d4e
import Definitions.hex_4e.hex_be.Def_WeightedCache3SUM_Alias_d92129e9a4741fac
import Definitions.hex_11.hex_f0.Def_WeightedCache3SUM_Alias_d98593d0ef804094
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Definitions.hex_62.hex_49.Def_WeightedCache3SUM_Alias_375bd97fc128be02
import Definitions.hex_2c.hex_eb.Def_WeightedCache3SUM_Alias_54f2bf19dfb01d66
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Definitions.hex_6b.hex_e5.Def_WeightedCache3SUM_Alias_9176929b72776235
import Theorems.hex_fa.hex_87.Thm_ThreeSum_LightPrimality_Procs_meets
import Definitions.hex_cb.hex_41.Def_WeightedCache3SUM_Alias_137b880911028d95
import Theorems.hex_b0.hex_9b.Thm_ThreeSum_LightPrimeChain_Procs_meets
import Theorems.hex_94.hex_ef.Thm_ThreeSum_LightPrimeMinimum_Procs_meets
import Definitions.hex_84.hex_f6.Def_WeightedCache3SUM_Alias_a00dee90c4e0ea45
import Definitions.hex_8f.hex_82.Def_WeightedCache3SUM_Alias_e3ff37f6db941441
import Definitions.hex_94.hex_c8.Def_WeightedCache3SUM_Alias_daea56ef26e5693b
import Definitions.hex_b4.hex_e1.Def_WeightedCache3SUM_Alias_874c626a95c648fa
import Definitions.hex_fc.hex_ce.Def_WeightedCache3SUM_Alias_e6a24ed55341e959
import Definitions.hex_5a.hex_92.Def_WeightedCache3SUM_Alias_4b4040d8de1fb856
import Definitions.hex_f1.hex_66.Def_WeightedCache3SUM_Alias_32e47c9a32bb047b
import Definitions.hex_fa.hex_2c.Def_WeightedCache3SUM_Alias_b5aa5d62f09c4909
import Theorems.hex_0f.hex_33.Thm_ThreeSum_LightReportingAffine_meets
import Definitions.hex_1d.hex_a5.Def_WeightedCache3SUM_Alias_7aba91d69ad782cd
import Definitions.hex_cf.hex_ee.Def_WeightedCache3SUM_Alias_4b224c9ee30c137c
import Definitions.hex_cc.hex_8b.Def_WeightedCache3SUM_Alias_dc0a334da481a327
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Definitions.hex_10.hex_c6.Def_WeightedCache3SUM_Alias_276ab4baf5d9c1f3
import Definitions.hex_57.hex_74.Def_WeightedCache3SUM_Alias_3cbba57b9f47c556
import Theorems.hex_40.hex_b3.Thm_ThreeSum_LightSignedBoxSetup_meets
import Theorems.hex_a9.hex_1e.Thm_ThreeSum_LightSignedLeafBatch_meets
import Theorems.hex_18.hex_8e.Thm_ThreeSum_LightSignedLeafCell_meets
import Definitions.hex_4f.hex_b1.Def_WeightedCache3SUM_Alias_d9b8d9638683d951
import Theorems.hex_6c.hex_e2.Thm_ThreeSum_LightSignedLeafTable_meets
import Theorems.hex_34.hex_b0.Thm_ThreeSum_LightSignedLeaf_meets
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab
import Definitions.hex_63.hex_7b.Def_WeightedCache3SUM_Alias_f253b70ba796e513
import Definitions.hex_61.hex_08.Def_WeightedCache3SUM_Alias_f8ab785e9a2d0c30
import Definitions.hex_3b.hex_c4.Def_WeightedCache3SUM_Alias_ec1662cc9a5130f8
import Definitions.hex_2c.hex_e6.Def_WeightedCache3SUM_Alias_30a2b7a89dd0955f
import Definitions.hex_73.hex_ab.Def_WeightedCache3SUM_Alias_27ed780ce9327add
import Definitions.hex_dc.hex_0b.Def_WeightedCache3SUM_Alias_8826bf5763f0492d
import Definitions.hex_ef.hex_a9.Def_WeightedCache3SUM_Alias_f43341f6361c2b0a
import Definitions.hex_a1.hex_11.Def_WeightedCache3SUM_Alias_e1f50da99510448e
import Definitions.hex_70.hex_81.Def_WeightedCache3SUM_Alias_366cab045a6bd6be
import Definitions.hex_72.hex_3e.Def_WeightedCache3SUM_Alias_15941a0ec739ebe6
import Definitions.hex_43.hex_31.Def_WeightedCache3SUM_Alias_db7e3579c631dfa5
import Definitions.hex_c7.hex_4b.Def_WeightedCache3SUM_Alias_8c6e823b5fcef3e6
import Definitions.hex_14.hex_98.Def_WeightedCache3SUM_Alias_3b570d79c28763f9
import Definitions.hex_3f.hex_b2.Def_WeightedCache3SUM_Alias_2968a7144f4e39f0
import Definitions.hex_de.hex_a3.Def_WeightedCache3SUM_Alias_075817043fa4e845
import Definitions.hex_34.hex_65.Def_WeightedCache3SUM_Alias_724c353a3aa82655
import Theorems.hex_bf.hex_b1.Thm_ThreeSum_LightSourceBuild_Procs_meets
import Definitions.hex_c8.hex_0c.Def_WeightedCache3SUM_Alias_eeb26d77a562e4ce
import Definitions.hex_61.hex_f4.Def_WeightedCache3SUM_Alias_9fe3fafc11d1cd65
import Definitions.hex_c1.hex_53.Def_WeightedCache3SUM_Alias_43ac03e64e78764d
import Definitions.hex_1a.hex_99.Def_WeightedCache3SUM_Alias_37fdacde3398ade3
import Definitions.hex_20.hex_97.Def_WeightedCache3SUM_Alias_26e627d087164e4a
import Definitions.hex_96.hex_aa.Def_WeightedCache3SUM_Alias_bff01fd4b2900a53
import Definitions.hex_18.hex_03.Def_WeightedCache3SUM_Alias_8f9b8fc511f535d5
import Definitions.hex_f5.hex_b5.Def_WeightedCache3SUM_Alias_27f79aa230fbddf9
import Definitions.hex_37.hex_03.Def_WeightedCache3SUM_Alias_5b14bc7229a63f1e
import Definitions.hex_46.hex_fa.Def_WeightedCache3SUM_Alias_4bb45babfe810a30
import Definitions.hex_73.hex_34.Def_WeightedCache3SUM_Alias_5dbf6f5b0c2deb9c
import Definitions.hex_f5.hex_22.Def_WeightedCache3SUM_Alias_a076d5b93ecac4d9
import Theorems.hex_04.hex_5c.Thm_ThreeSum_LightSourceResidues_meets
import Definitions.hex_ac.hex_d8.Def_WeightedCache3SUM_Alias_ce5ff1e60c39fd21
import Definitions.hex_bf.hex_ec.Def_WeightedCache3SUM_Alias_e80b8f80e26e0eba
import Theorems.hex_18.hex_78.Thm_ThreeSum_LightSourceRowScan_count_zero
import Theorems.hex_f5.hex_63.Thm_ThreeSum_LightSourceRowScan_hash_zero
import Definitions.hex_45.hex_90.Def_WeightedCache3SUM_Alias_d4ec36c7dcd9fa6e
import Theorems.hex_c0.hex_28.Thm_ThreeSum_LightSourceStages_Procs_meets
import Theorems.hex_a6.hex_7b.Thm_ThreeSum_LightSourceStages_ZetaProcs_meets
import Definitions.hex_c3.hex_65.Def_WeightedCache3SUM_Alias_b9dca0c4b48e489f
import Theorems.hex_34.hex_a6.Thm_ThreeSum_LightSparseQuery_meets
import Definitions.hex_97.hex_d7.Def_WeightedCache3SUM_Alias_5c1e55e66cf081b7
import Definitions.hex_77.hex_af.Def_WeightedCache3SUM_Alias_f29d07b5f5ce2e2c
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_bf.hex_8a.Thm_ThreeSum_LightSubsetEnumeration_output_length
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
import Definitions.hex_30.hex_5c.Def_WeightedCache3SUM_Alias_037fdff845f4735d
import Definitions.hex_ed.hex_55.Def_WeightedCache3SUM_Alias_8a94481881de516b
import Definitions.hex_7d.hex_22.Def_WeightedCache3SUM_Alias_66dd70707634c020
import Definitions.hex_fc.hex_48.Def_WeightedCache3SUM_Alias_cdc5e7727f35fd80
import Definitions.hex_55.hex_b3.Def_WeightedCache3SUM_Alias_7018b9952430b957
import Definitions.hex_55.hex_91.Def_WeightedCache3SUM_Alias_5471e369d555e9e5
import Definitions.hex_37.hex_2b.Def_WeightedCache3SUM_Alias_de9d37b5900d1a92
import Definitions.hex_e5.hex_7f.Def_WeightedCache3SUM_Alias_a495b72bdff1a7b5
import Definitions.hex_14.hex_0c.Def_WeightedCache3SUM_Alias_b5410f4bcc10d599
import Definitions.hex_d5.hex_84.Def_WeightedCache3SUM_Alias_faf0bf412734022a
import Theorems.hex_ca.hex_bd.Thm_ThreeSum_LightWeightedEnumeration_output_length
import Theorems.hex_94.hex_6d.Thm_ThreeSum_LightWeightedEnumeration_output_zero
import Theorems.hex_d1.hex_dd.Thm_ThreeSum_LightWeightedEnumeration_total_succ
import Theorems.hex_79.hex_35.Thm_ThreeSum_LightWeightedEnumeration_total_zero
import Definitions.hex_70.hex_77.Def_WeightedCache3SUM_Alias_280261ae8ac7fab5
import Definitions.hex_bb.hex_02.Def_WeightedCache3SUM_Alias_c0e528b1e0cee255
import Definitions.hex_78.hex_e7.Def_WeightedCache3SUM_Alias_44f02ed11cdb23f7
import Definitions.hex_0e.hex_34.Def_WeightedCache3SUM_Alias_d110f06b53aa1a96
import Definitions.hex_68.hex_69.Def_WeightedCache3SUM_Alias_197272b1cee37ac5
import Theorems.hex_e9.hex_b8.Thm_ThreeSum_LocalCoverBounds_localPrime_pos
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
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets
import Theorems.hex_7a.hex_27.Thm_ThreeSum_ReportingHostSuffix_liftSet_card
import Theorems.hex_8f.hex_93.Thm_ThreeSum_ReportingHostSuffix_liftSet_empty
import Theorems.hex_68.hex_3e.Thm_ThreeSum_ReportingHostSuffix_mem_lowerSet
import Theorems.hex_fa.hex_6c.Thm_ThreeSum_ReportingHostSuffix_shiftEmbedding_val
import Theorems.hex_da.hex_56.Thm_ThreeSum_SignedLeaf_mem_explicitMissing
import Definitions.hex_b5.hex_d3.Def_WeightedCache3SUM_Alias_470e48753c64c7fc
import Theorems.hex_ff.hex_40.Thm_ThreeSum_SourceBandBankLayout_At_of_kept
import Theorems.hex_76.hex_36.Thm_ThreeSum_SourceBandData_At_of_kept
import Theorems.hex_35.hex_6f.Thm_ThreeSum_SourceBandLayout_header_end
import Definitions.hex_b6.hex_59.Def_WeightedCache3SUM_Alias_78e5c19e1b3827d6
import Theorems.hex_c9.hex_7d.Thm_ThreeSum_SourceBuckets_offset_zero
import Theorems.hex_3a.hex_00.Thm_ThreeSum_SourceFiniteInputs_cover_ends
import Theorems.hex_2d.hex_eb.Thm_ThreeSum_SourceFlagProduct_product_zero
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
import Theorems.hex_1e.hex_74.Thm_ThreeSum_Switch_mem_candidates
import Theorems.hex_6b.hex_a9.Thm_ThreeSum_WantedPairs_count_zero
import Theorems.hex_c2.hex_01.Thm_ThreeSum_WantedPairs_pairs_zero
import Theorems.hex_f9.hex_bc.Thm_ThreeSum_WeightedScore_corrections_zero
import Theorems.hex_a3.hex_5e.Thm_ThreeSum_WeightedScore_remaining_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.Arithmetic.missWeight_zero
attribute [local simp] ThreeSum.BandRawA.count_zero
attribute [local simp] ThreeSum.BandRawA.firstRows_zero
attribute [local simp] ThreeSum.BandRawA.mem_finiteAIndices
attribute [local simp] ThreeSum.BandRawA.mem_finiteAllProducts
attribute [local simp] ThreeSum.BandRawA.mem_finiteBandPositions
attribute [local simp] ThreeSum.BandRawA.mem_finiteOwnerProduct
attribute [local simp] ThreeSum.BandWeightedScore.partialScore_zero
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
attribute [local simp] ThreeSum.BlockIndexedQuery.prefixIndices_card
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
attribute [local simp] ThreeSum.BlockSourceEncoding.modulus_cast
attribute [local simp] ThreeSum.BlockSourceFlags.candidateIndices_fin
attribute [local simp] ThreeSum.BlockSourceOccurrenceOrder.outputOccurrences_representative
attribute [local simp] ThreeSum.BoxStages.mem_prefix
attribute [local simp] ThreeSum.BoxStages.prefix_all
attribute [local simp] ThreeSum.BoxStages.prefix_zero
attribute [local simp] ThreeSum.BoxStages.stageValue_all
attribute [local simp] ThreeSum.BoxStages.stageValue_zero
attribute [local simp] ThreeSum.ColorClassLists.value_fin
attribute [local simp] ThreeSum.CyclicFold.asPolynomial_replicate_zero
attribute [local simp] ThreeSum.ExplicitLayers.leaves_length
attribute [local simp] ThreeSum.ExplicitLayers.missing_length
attribute [local simp] ThreeSum.ExplicitLayers.valueSum_zero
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
attribute [local simp] ThreeSum.LightBoxSum.partialSum_length
attribute [local simp] ThreeSum.LightClassFilter.items_zero
attribute [local simp] ThreeSum.LightHistogram.count_zero
attribute [local simp] ThreeSum.LightKaratsuba.window_sub
attribute [local simp] ThreeSum.LightLeafSum.partialSum_length
attribute [local simp] ThreeSum.LightSourceRowScan.count_zero
attribute [local simp] ThreeSum.LightSourceRowScan.hash_zero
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
attribute [local simp] ThreeSum.ReportingHostSuffix.liftSet_card
attribute [local simp] ThreeSum.ReportingHostSuffix.liftSet_empty
attribute [local simp] ThreeSum.ReportingHostSuffix.mem_lowerSet
attribute [local simp] ThreeSum.ReportingHostSuffix.shiftEmbedding_val
attribute [local simp] ThreeSum.SignedLeaf.mem_explicitMissing
attribute [local simp] ThreeSum.SourceBuckets.offset_zero
attribute [local simp] ThreeSum.SourceFlagProduct.product_zero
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
attribute [local simp] ThreeSum.Switch.mem_candidates
attribute [local simp] ThreeSum.WantedPairs.count_zero
attribute [local simp] ThreeSum.WantedPairs.pairs_zero
attribute [local simp] ThreeSum.WeightedScore.corrections_zero
attribute [local simp] ThreeSum.WeightedScore.remaining_zero
set_option autoImplicit false
open ThreeSum ThreeSum.LightEncodedColorSources
open Light GlobalEncoding LocalCoverBounds BlockSourceEncoding SourceFiniteInputs
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
variable {lim : Limits} {d : ℕ}
namespace ThreeSum.LightEncodedColorSources
theorem _root_.solution {μ : ℕ → ℤ} {free bv be cv ce g p M h J cut U : ℕ} [NeZero M] {hg : 0 < g}
    {originalB originalC B C xs : List ℤ} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d + J * (512 * h) + 17 ≤ lim.depth) (hp : 0 < p)
    (hcut : cut ≤ J * (512 * h)) (hbv : bv + originalB.length ≤ free) (hcv : cv + originalC.length ≤ free)
    (hbe : be + 2 ≤ free) (hce : ce + 2 ≤ free)
    (hspace : LightSourceControlsHost.space (sourceBase free p M h J xs) B.length C.length g p h J cut U M ≤ lim.space)
    (hword : (LightSourceControlsHost.word B.length C.length g p h J cut U M : ℤ) ≤ lim.word)
    (hB : LightBandPreprocessing.Represents μ bv be g hg originalB B hsB)
    (hC : LightBandPreprocessing.Represents μ cv ce g hg originalC C hsC) (hboundB : ∀ z ∈ originalB, |z| ≤ (U : ℤ))
    (hboundC : ∀ z ∈ originalC, |z| ≤ (U : ℤ)) (hcover : LightCoverKeyData.Stored μ free h J)
    (hwanted :
      LightWantedSetup.Output μ (LightGuardedWanted.wantedFree free h J xs.length) M (LightGuardedWanted.left p xs)
        (LightGuardedWanted.right h J) (3 * xs.length) (LightGuardedWanted.totalKeys h J)
        (RawAKeyLists.selected M p xs h J)) :
    Meets lim program 80 d [h, J, cut, bv, be, cv, ce, g, p, LightGuardedWanted.wantedFree free h J xs.length, free] μ
      (time B.length C.length g p h J cut U M)
      (fun r ν =>
        SourceFiniteData.Stored ν (sourceBase free p M h J xs) g p h J cut B C (RawAKeyLists.selected M p xs h J : ℤ)
            r ∧
          LightCoverKeyData.Stored ν free h J ∧
            LightWantedSetup.Output ν (LightGuardedWanted.wantedFree free h J xs.length) M
                (LightGuardedWanted.left p xs) (LightGuardedWanted.right h J) (3 * xs.length)
                (LightGuardedWanted.totalKeys h J) (RawAKeyLists.selected M p xs h J) ∧
              Kept μ ν (sourceBase free p M h J xs)) :=
  by
  let base := sourceBase free p M h J xs
  let out := LightGuardedWanted.wantedFree free h J xs.length
  have hout : out = LightCoverKeyData.keyEnd free h J + 3 * xs.length := rfl
  have hheader : out + 4 ≤ base := EncodedColorWantedData.header_le_nextFree ..
  have hkey : LightCoverKeyData.keyEnd free h J ≤ base := by omega
  have hfree20 : free + 20 ≤ base := (EncodedColorCoverData.header_end free h J).trans hkey
  have hcontrolSpace : LightSourceControls.space (LightSourceControlsHost.sourceBase base) h J ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hbase : base + 3 ≤ lim.space :=
    by
    unfold LightSourceControls.space LightSourceControlsHost.sourceBase at hcontrolSpace
    omega
  have hcontrolWord : (LightSourceControls.word h J cut : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hall (z : ℕ) (hz : z ≤ LightSourceControls.word h J cut) : (z : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hz).trans hcontrolWord
  have hJ := hall J (by unfold LightSourceControls.word; omega)
  have hLP := hall (localPrime h) (by unfold LightSourceControls.word; omega)
  have hL := hall (512 * h) (by unfold LightSourceControls.word; omega)
  have hT := hall (scheduleSize h) (by unfold LightSourceControls.word; omega)
  have hMod := hall (modulus h J) (by unfold LightSourceControls.word; omega)
  have hcap : (localBucketCap h : ℤ) ≤ lim.word :=
    by
    have hhost : (LightSourceBandHost.word B.length C.length g p h J U M : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
    have hbanks : (LightSourceBandBanks.word B.length C.length h J : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (le_max_right _ _)).trans hhost
    have hh : (LightSourceBandBankStep.word B.length C.length h J : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (le_max_left _ _)).trans hbanks
    have hsmall : localBucketCap h ≤ LightSourceBandBankStep.word B.length C.length h J :=
      by
      unfold LightSourceBandBankStep.word LightBlockSourceRetainedHost.word LightSourcePreparation.word
        LightSourceMaskFlags.word LightSourceRowFlag.word
      generalize 2 ^ (J * (512 * h) + 1) = power
      omega
    exact (Int.ofNat_le.mpr hsmall).trans hh
  have hpower (i : ℕ) (hi : i ≤ J) : ((localPrime h ^ i : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (localPrime_pos h) hi)).trans hMod
  obtain ⟨rLP, rCap, rL, rT, rMaps, rCandidates, rLeft, rRight⟩ := EncodedColorCoverData.source_controls hcover
  obtain ⟨eMaps, eCandidates, eLeft, eRight⟩ := cover_ends free h J
  have hmaps : (maps free h : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (show maps free h ≤ lim.space by omega)).trans hw
  have hcandidates : (candidates free h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show candidates free h ≤ lim.space by omega)).trans hw
  have hleft : (leftCounts free h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show leftCounts free h ≤ lim.space by omega)).trans hw
  have hright : (rightCounts free h : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show rightCounts free h ≤ lim.space by omega)).trans hw
  have readBase : μ (out + 2) = (base : ℤ) := EncodedColorWantedData.nextFree_read hwanted
  have readBaseRuntime : μ (((LightGuardedWanted.wantedFree free h J xs.length : ℤ) + 2).toNat) = (base : ℤ) :=
    by
    rw [show ((LightGuardedWanted.wantedFree free h J xs.length : ℤ) + 2).toNat = out + 2 by dsimp only [out]; omega]
    exact readBase
  have addFree6 : ((free : ℤ) + 6).toNat = free + 6 := by omega
  have addFree7 : ((free : ℤ) + 7).toNat = free + 7 := by omega
  have addFree8 : ((free : ℤ) + 8).toNat = free + 8 := by omega
  have addFree10 : ((free : ℤ) + 10).toNat = free + 10 := by omega
  have addFree12 : ((free : ℤ) + 12).toNat = free + 12 := by omega
  have addFree13 : ((free : ℤ) + 13).toNat = free + 13 := by omega
  have addFree14 : ((free : ℤ) + 14).toNat = free + 14 := by omega
  have addFree15 : ((free : ℤ) + 15).toNat = free + 15 := by omega
  apply Meets.of_body (p := 80) (by rfl : program[80]? = some (body 74 79))
  unfold body time
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (base : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, readBaseRuntime]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [readBaseRuntime] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, readBaseRuntime] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (out + 3 : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (localPrime h : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, rLP, addFree6]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [rLP, addFree6] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, rLP, addFree6] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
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
    |
      refine
        _root_.Light.Ends.callToThen
          ((LightNatPower.meets (d := d + 1) (by rfl : program[74]? = some LightNatPower.body) μ hJ hpower) _
            (by omega))
          ?_ ?_ ?_ ?_
    |
      refine
        _root_.Light.Ends.callToThen
          (LightNatPower.meets (d := d + 1) (by rfl : program[74]? = some LightNatPower.body) μ hJ hpower) ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
    on_goal -1 => (rintro rMod ν₀ ⟨hrMod, hmem⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  subst ν₀
  have hrMod' : rMod = (modulus h J : ℤ) := hrMod
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (512 * h : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, rL, addFree8]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [rL, addFree8] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, rL, addFree8] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (localBucketCap h : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, rCap, addFree7]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [rCap, addFree7] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, rCap, addFree7] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (scheduleSize h : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, rT, addFree10]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [rT, addFree10] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, rT, addFree10] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (maps free h : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, rMaps, addFree12]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [rMaps, addFree12] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, rMaps, addFree12] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (candidates free h : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, rCandidates, addFree13]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [rCandidates, addFree13] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, rCandidates, addFree13] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (leftCounts free h : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, rLeft, addFree14]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [rLeft, addFree14] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, rLeft, addFree14] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (rightCounts free h : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, rRight, addFree15]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [rRight, addFree15] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, rRight, addFree15] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  have hSource :=
    (LightSourceFinitePrepared.meets LightSourceControlsHostProgram.programProcs (d := d + 1) (μ := μ) (free := free)
          (base := base) (p := p) (h := h) (J := J) (cut := cut) (U := U) (M := M) (xs := xs) hw (by omega) hp hcut
          (by omega) (by omega) (by omega) (by omega) (by change out + 3 < base; omega) hspace hword hB hC hboundB
          hboundC hcover hwanted).append
      [body 74 79]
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
    | refine _root_.Light.Ends.callToThen (hSource _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen hSource ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, LightSourceFinitePrepared.args, hrMod']
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [LightSourceFinitePrepared.args, hrMod'] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, LightSourceFinitePrepared.args, hrMod'] <;> omega)
    on_goal -1 => (rintro r ν ⟨sources, cover, kept⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  exact ⟨sources, cover, EncodedColorWantedData.of_kept hwanted kept le_rfl, kept⟩
end ThreeSum.LightEncodedColorSources
