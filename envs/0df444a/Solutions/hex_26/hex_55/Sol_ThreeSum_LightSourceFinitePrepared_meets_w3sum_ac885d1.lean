-- Prove2me | solution 1 for ThreeSum.LightSourceFinitePrepared.meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T17:18:54.740092+00:00
-- url     : https://prove2.me/submissions/5e391e6d-085b-49a2-992c-e1dc3074fb1a

import Definitions.hex_de.hex_88.Def_Submission_ThreeSum_SourceFiniteData
import Definitions.hex_69.hex_12.Def_Submission_ThreeSum_LightSourceFinitePrepared
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_11.hex_cf.Thm_Light_Need_Ok_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_1d.hex_2c.Thm_Light_Seg_of_kept
import Theorems.hex_37.hex_d6.Thm_Light_SolvedIn_mono
import Theorems.hex_83.hex_2c.Thm_Light_SolvesN_meets
import Theorems.hex_50.hex_fb.Thm_Light_Solves_meets
import Theorems.hex_86.hex_9f.Thm_ThreeSum_BandRawA_Stored_of_kept
import Definitions.hex_c0.hex_70.Def_WeightedCache3SUM_Alias_00da40658bb1c003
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
import Definitions.hex_69.hex_b5.Def_WeightedCache3SUM_Alias_84a6d1c69132a490
import Definitions.hex_d9.hex_23.Def_WeightedCache3SUM_Alias_cd0e44d57dc54f82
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
import Definitions.hex_70.hex_43.Def_WeightedCache3SUM_Alias_54cf43efc96d8adf
import Theorems.hex_cf.hex_73.Thm_ThreeSum_LightLeafSum_meets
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
import Definitions.hex_45.hex_90.Def_WeightedCache3SUM_Alias_d4ec36c7dcd9fa6e
import Theorems.hex_c0.hex_28.Thm_ThreeSum_LightSourceStages_Procs_meets
import Theorems.hex_a6.hex_7b.Thm_ThreeSum_LightSourceStages_ZetaProcs_meets
import Definitions.hex_c3.hex_65.Def_WeightedCache3SUM_Alias_b9dca0c4b48e489f
import Theorems.hex_34.hex_a6.Thm_ThreeSum_LightSparseQuery_meets
import Definitions.hex_97.hex_d7.Def_WeightedCache3SUM_Alias_5c1e55e66cf081b7
import Definitions.hex_77.hex_af.Def_WeightedCache3SUM_Alias_f29d07b5f5ce2e2c
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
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
import Definitions.hex_70.hex_77.Def_WeightedCache3SUM_Alias_280261ae8ac7fab5
import Definitions.hex_bb.hex_02.Def_WeightedCache3SUM_Alias_c0e528b1e0cee255
import Definitions.hex_78.hex_e7.Def_WeightedCache3SUM_Alias_44f02ed11cdb23f7
import Definitions.hex_0e.hex_34.Def_WeightedCache3SUM_Alias_d110f06b53aa1a96
import Definitions.hex_68.hex_69.Def_WeightedCache3SUM_Alias_197272b1cee37ac5
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets
import Definitions.hex_b5.hex_d3.Def_WeightedCache3SUM_Alias_470e48753c64c7fc
import Theorems.hex_ff.hex_40.Thm_ThreeSum_SourceBandBankLayout_At_of_kept
import Theorems.hex_76.hex_36.Thm_ThreeSum_SourceBandData_At_of_kept
import Definitions.hex_b6.hex_59.Def_WeightedCache3SUM_Alias_78e5c19e1b3827d6
import Theorems.hex_3a.hex_00.Thm_ThreeSum_SourceFiniteInputs_cover_ends
import Theorems.hex_84.hex_d7.Thm_ThreeSum_SourceFiniteInputs_cover_input
import Theorems.hex_62.hex_09.Thm_ThreeSum_SourceFiniteInputs_prepared_bound
import Theorems.hex_82.hex_6b.Thm_ThreeSum_SourceFiniteInputs_prepared_headers
import Theorems.hex_d9.hex_bb.Thm_ThreeSum_SourceFiniteInputs_prepared_read
import Theorems.hex_d7.hex_1a.Thm_ThreeSum_SourceFiniteInputs_selected_abs_le
import Theorems.hex_8d.hex_e3.Thm_ThreeSum_SourceFiniteInputs_wanted_shift_read


set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceFinitePrepared
open Light GlobalEncoding LocalCoverBounds BlockSourceEncoding SourceFiniteInputs
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightSourceFinitePrepared
theorem _root_.solution {pMain : ℕ} (R : LightSourceControlsHost.Procs P pMain)
    {μ : ℕ → ℤ} {free base bv be cv ce g p h J cut U M : ℕ} [NeZero M]
    {hg : 0 < g} {originalB originalC B C xs : List ℤ}
    {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+16 ≤ lim.depth)
    (hp : 0 < p) (hcut : cut ≤ J*(512*h))
    (hbv : bv+originalB.length ≤ base) (hcv : cv+originalC.length ≤ base)
    (hbe : be+2 ≤ base) (hce : ce+2 ≤ base)
    (hshiftCell : LightGuardedWanted.wantedFree free h J xs.length+3 < base)
    (hspace : LightSourceControlsHost.space base B.length C.length g p h J cut U M ≤ lim.space)
    (hword : (LightSourceControlsHost.word B.length C.length g p h J cut U M : ℤ) ≤ lim.word)
    (hB : LightBandPreprocessing.Represents μ bv be g hg originalB B hsB)
    (hC : LightBandPreprocessing.Represents μ cv ce g hg originalC C hsC)
    (hboundB : ∀ z ∈ originalB, |z| ≤ (U : ℤ)) (hboundC : ∀ z ∈ originalC, |z| ≤ (U : ℤ))
    (hcover : LightCoverKeyData.Stored μ free h J)
    (hwanted : LightWantedSetup.Output μ (LightGuardedWanted.wantedFree free h J xs.length) M
      (LightGuardedWanted.left p xs) (LightGuardedWanted.right h J)
      (3*xs.length) (LightGuardedWanted.totalKeys h J) (RawAKeyLists.selected M p xs h J)) :
    Meets lim P pMain d (args free base bv be cv ce g p h J cut xs.length) μ
      (LightSourceControlsHost.time B.length C.length g p h J cut U M)
      (fun r ν => SourceFiniteData.Stored ν base g p h J cut B C
        (RawAKeyLists.selected M p xs h J : ℤ) r ∧ LightCoverKeyData.Stored ν free h J ∧ Kept μ ν base) := by
  have hkey : LightCoverKeyData.keyEnd free h J ≤ base := by
    unfold LightGuardedWanted.wantedFree at hshiftCell
    omega
  obtain ⟨hmaps,hcandidates,hleft,hright⟩ := cover_ends free h J
  obtain ⟨hlenB,hcountB⟩ := prepared_headers hB
  obtain ⟨hlenC,hcountC⟩ := prepared_headers hC
  have H := R.meets (μ := μ) (srcL := bv) (headL := be) (srcR := cv) (headR := ce)
    (shiftCell := LightGuardedWanted.wantedFree free h J xs.length+3) (base := base)
    (NL := B.length) (NR := C.length) (g := g) (p := p) (h := h) (J := J) (cut := cut) (U := U) (D := M)
    (maps := maps free h) (candidates := candidates free h) (histL := leftCounts free h) (histR := rightCounts free h)
    (shift := (RawAKeyLists.selected M p xs h J : ℤ)) (fun j => B.getD j 0) (fun j => C.getD j 0)
    hw hd hg hp hcut (by have hl := hB.2.1; omega) (by have hl := hC.2.1; omega)
    hbe hce hshiftCell (hmaps.trans hkey) (hcandidates.trans hkey) (hleft.trans hkey) (hright.trans hkey)
    hspace hword (selected_abs_le M p h J xs) hlenB hlenC hcountB hcountC
    (wanted_shift_read hwanted) (prepared_read hB) (prepared_read hC)
    (prepared_bound hB hboundB) (prepared_bound hC hboundC) (cover_input hcover)
  apply H.mono le_rfl
  intro r ν ⟨hr,hcontrols,hbuckets,hbanks,hkeep⟩
  exact ⟨⟨hr,hcontrols,hbuckets,hbanks⟩,hcover.of_kept (fun a ha => hkeep a (ha.trans_le hkey)),hkeep⟩
end ThreeSum.LightSourceFinitePrepared
