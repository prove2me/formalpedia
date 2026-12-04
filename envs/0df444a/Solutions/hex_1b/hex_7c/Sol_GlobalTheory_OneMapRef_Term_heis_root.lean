-- Prove2me | solution 1 for GlobalTheory.OneMapRef.Term.heis_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:30:06.53606+00:00
-- url     : https://prove2.me/submissions/5e25f14b-bcea-4b64-a890-4d807704c2cd

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctions
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalNegFirstFamilyFrameCartanMove
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormIntegrality
import Definitions.hex_b5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormSignExists
import Definitions.hex_32.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFinitePointMovesVacuumToProjectionStatement
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormPeriodRelation
import Definitions.hex_a7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicThetaOfTestFunctionExistsLawsFockVectorsStatement
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransport
import Definitions.hex_c0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionFixesLevelVectorUpToUnit
import Definitions.hex_98.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HostElementIdempotentModTwo
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_00.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormSignIndependent
import Theorems.hex_91.hex_ae.Thm_GlobalTheory_OneMapRef_Term_heis_congr
import Theorems.hex_2b.hex_e0.Thm_GlobalTheory_OneMapRef_Term_exists_split
import Theorems.hex_da.hex_f0.Thm_GlobalTheory_OneMapRef_Term_smul_mem_of_int
import Theorems.hex_6c.hex_18.Thm_GlobalTheory_OneMapRef_Term_finW_eq_colM
import Theorems.hex_95.hex_06.Thm_GlobalTheory_OneMapRef_Term_colM_mem
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_OneMapRef_Term_actO_colM
import Theorems.hex_26.hex_61.Thm_GlobalTheory_OneMapRef_Term_inc_smul_finW
import Theorems.hex_85.hex_c9.Thm_GlobalTheory_OneMapRef_Term_finW_nsmul
import Theorems.hex_22.hex_9e.Thm_GlobalTheory_OneMapRef_Term_finW_mem
import Theorems.hex_94.hex_ac.Thm_GlobalTheory_OneMapRef_Term_nsmul_mem_of_le
import Theorems.hex_ff.hex_2b.Thm_GlobalTheory_OneMapRef_Term_isMov_latG
import Theorems.hex_0f.hex_6c.Thm_GlobalTheory_OneMapRef_Term_actO_split
import Theorems.hex_a2.hex_11.Thm_GlobalTheory_OneMapRef_Term_actO_smul
import Theorems.hex_42.hex_bc.Thm_GlobalTheory_OneMapRef_Term_actO_sub_self
import Theorems.hex_46.hex_f7.Thm_GlobalTheory_OneMapRef_Term_nsmul_root_mem
import Theorems.hex_42.hex_76.Thm_GlobalTheory_OneMapRef_Term_root_cong
import Theorems.hex_21.hex_1e.Thm_GlobalTheory_OneMapRef_Term_exists_pow
import Theorems.hex_28.hex_d3.Thm_GlobalTheory_OneMapRef_Term_isMov_fmt_one
import Theorems.hex_b2.hex_37.Thm_GlobalTheory_OneMapRef_Term_char_hatA
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_76.hex_59.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_split
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_48.hex_21.Thm_GlobalTheory_AdTh_MovedDatum_actO_smul
import Theorems.hex_e1.hex_08.Thm_GlobalTheory_AdTh_SplitClass_exists_split
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_45.Thm_GlobalTheory_AppellHumbert_exists_split
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_46.hex_47.Thm_GlobalTheory_Dict_DualMark_nsmul_mem
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_95.hex_f0.Thm_GlobalTheory_IdemSupport_exists_split
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b7.hex_ff.Thm_GlobalTheory_KS_Primitive_exists_split
import Theorems.hex_6c.hex_27.Thm_GlobalTheory_KS_Square_exists_split
import Theorems.hex_3d.hex_36.Thm_GlobalTheory_Ker_LevEig_actO_sub
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ker_TorusMean_finW_nsmul
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_17.hex_6f.Thm_GlobalTheory_LevelCoverCompare_exists_split
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_1d.hex_c3.Thm_GlobalTheory_SW_Emb_sub_mem
import Theorems.hex_e8.hex_0e.Thm_GlobalTheory_SW_Model_stdL_mem_Vset
import Theorems.hex_27.hex_ff.Thm_GlobalTheory_SW_PhiNorm_smul_mem_smul
import Theorems.hex_c5.hex_3b.Thm_GlobalTheory_SW_stdL_mem_Vset
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_d6.hex_91.Thm_GlobalTheory_SecRingIso_PresMul_exists_pow
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_dd.hex_10.Thm_GlobalTheory_TensLatMove_intAf_one
import Theorems.hex_7f.hex_63.Thm_GlobalTheory_TensLatMove_mem_hatA_iff
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_87.hex_aa.Thm_GlobalTheory_UnRep_NormOne_exists_split
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_3d.hex_bf.Thm_GlobalTheory_WeilUnramifiedCompare_intAf_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.Term
open GlobalTheory.Ker GlobalTheory.TensLatMove
variable {D : D7} {S T : HSp D}
set_option maxHeartbeats 1600000
namespace GlobalTheory.OneMapRef.Term
theorem _root_.solution (C : Ctx S T) {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
    {h : GA D S} {g : GA D T} {Λ : Lt D.host.E S.rank} (hΛ : Λ ∈ Vset D.host.E S.rank 1)
    (hmv : IsMov (fmtC S h) (stdL D.host.E S.rank) Λ) (hL : SelfD C.X (latG T g)) {f : WO S T → ℂ}
    (hf : ∀ u ∈ hatA S T (tens Λ (latG T g)), heisO C.ψ S T (2 • u) f = f)
    {ι mk : Dw.La →ₗ[𝓞 D.host.E] (Fin T.rank → D.host.E)} (hι : ∀ a, ι a ∈ latG T 1) (hmk : ∀ a, mk a ∈ latG T g)
    (hm : MarkAd (T := T) rfl l ι g mk) {N k B : ℕ} (hN : l.M ∣ N)
    (hN' : Ideal.span {(N : 𝓞 D.host.E)} • stdL D.host.E S.rank ≤ Λ) (hk : Nat.Coprime k l.M)
    (hk' : Ideal.span {(k : 𝓞 D.host.E)} • stdL D.host.E S.rank ≤ Λ) (hB : B ≠ 0) {e : Formalism.L2.Theta.AE D}
    {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) (hP : ∀ PP ∈ P, (B : 𝓞 D.host.E) ∉ PP.asIdeal) (hs : SuppAt e S h)
    {Y₀ Y : (Fin S.rank → LevQ Dw l) → Matrix (Fin S.rank) (Fin T.rank) D.host.E}
    (hY₀ : IsRoots l (latG T 1) ι l.M Y₀) (hY : IsRoots l (latG T g) mk N Y) {q : Fin S.rank → LevQ Dw l}
    (hq : ∀ b, (B : 𝓞 D.host.E) • q b = 0) :
    heisO C.ψ S T (actO S T h g (finW S T (Y₀ q))) f = heisO C.ψ S T (finW S T (Y q)) f := by
  have hV := Base.stdL_mem_Vset (E := D.host.E) S.rank 1
  have m1 : ∀ u ∈ hatA S T (tens (stdL D.host.E S.rank) (latG T g)), actO S T h 1 u ∈ hatA S T (tens Λ (latG T g)) :=
    fun u hu => (mem_hatA_iff S T C.m.gS h 1 _ _ _ _ hmv (isMov_fmt_one _) _).2 ⟨u, hu, rfl⟩
  have m2 : ∀ u ∈ hatA S T (tens (stdL D.host.E S.rank) (latG T 1)), actO S T h g u ∈ hatA S T (tens Λ (latG T g)) :=
    fun u hu => (mem_hatA_iff S T C.m.gS h g _ _ _ _ hmv (isMov_latG g) _).2 ⟨u, hu, rfl⟩
  choose a ha ea ya using fun b => (hY q b).1
  choose a₀ ha₀ ea₀ ya₀ using fun b => (hY₀ q b).1
  have f1 : actO S T 1 g (finW S T (Y₀ q)) - finW S T (Y q) ∈ hatA S T (tens (stdL D.host.E S.rank) (latG T g)) := by
    rw [finW_eq_colM, finW_eq_colM, actO_colM, ← map_sub]
    exact colM_mem fun b => root_cong hι hm (ha b) (ha₀ b) ((ea₀ b).trans (ea b).symm) (ya b) (ya₀ b)
  have f2 : ∀ n : ℕ, (∀ b, (n : 𝓞 D.host.E) • q b = 0) →
      n • finW S T (Y q) ∈ hatA S T (tens (stdL D.host.E S.rank) (latG T g)) := fun n hn => by
    rw [← finW_nsmul]
    exact finW_mem fun b => nsmul_root_mem hmk (ha b) (ya b) (by rw [ea b]; exact hn b)
  have hMb : (l.M : 𝓞 D.host.E) ∈ l.Mb := by
    have hMM : (l.M : 𝓞 D.host.E) ∈ l.Mb * Mfr l := l.prod.ge (Ideal.subset_span rfl)
    exact Ideal.mul_le_left hMM
  have f3 := f2 l.M fun b => by
    rw [← ea b, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hMb trivial
  have f4 : (e + cA D e) • finW S T (Y q) ∈ hatA S T (tens (stdL D.host.E S.rank) (latG T g)) := by
    have hB0 : (B : 𝓞 D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hB
    have hB1 : (B : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hB
    have i1 : finPart D (e * incA D (B : D.host.E)⁻¹) ∈ Formalism.L2.Theta.intAE D := by
      obtain ⟨⟨es, hes, rfl⟩, -⟩ := he
      rw [Finset.sum_mul, map_sum]
      refine sum_mem fun PP hPP => ?_
      by_contra hn
      exact hP PP hPP (((hes PP hPP).2 _ hB0).2 hn)
    have i2 : incA D (B : D.host.E)⁻¹ * (B : Formalism.L2.Theta.AE D) = 1 := by
      rw [← map_natCast (incA D), ← RingHom.map_mul, inv_mul_cancel₀ hB1, RingHom.map_one]
    have i3 : cA D (incA D (B : D.host.E)⁻¹) * (B : Formalism.L2.Theta.AE D) = 1 := by
      rw [← map_natCast (cA D), ← RingHom.map_mul, i2, RingHom.map_one]
    obtain ⟨j1, j2⟩ := smul_mem_of_int hV i1 (f2 B hq)
    rw [← Nat.cast_smul_eq_nsmul (Formalism.L2.Theta.AE D), smul_smul] at j1 j2
    rw [mul_assoc, i2, mul_one] at j1
    rw [RingHom.map_mul, mul_assoc, i3, mul_one] at j2
    rw [add_smul]
    exact add_mem j1 j2
  have f5 : k • (actO S T h g (finW S T (Y₀ q)) - finW S T (Y q)) ∈ hatA S T (tens Λ (latG T g)) := by
    have := add_mem (nsmul_mem (m1 _ f1) k) (sub_mem (nsmul_mem (m1 _ f4) k) (nsmul_mem_of_le hk' f4))
    rwa [← nsmul_sub, ← actO_sub_self hs, LevEig.actO_sub, ← actO_split, ← nsmul_add, sub_add_sub_cancel] at this
  obtain ⟨j, hj⟩ := exists_pow fun b => (hY q b).2
  obtain ⟨j₀, hj₀⟩ := exists_pow fun b => (hY₀ q b).2
  obtain ⟨s, hs, t, ht, est⟩ := exists_split l hk (max j j₀)
  have g1 : ∀ s ∈ l.Mb ^ max j j₀, ∃ u ∈ hatA S T (tens Λ (latG T g)),
      incA D (s : D.host.E) • actO S T h g (finW S T (Y₀ q)) = (2 * l.M) • u := fun s hs => by
    obtain ⟨u, hu, eu⟩ := hj₀ _ (le_max_right _ _) s hs
    refine ⟨_, m2 _ (finW_mem hu), ?_⟩
    rw [← actO_smul, inc_smul_finW, eu, finW_nsmul]
    exact map_nsmul (TensLatMove.actHom S T h g) _ _
  have g2 : ∀ s ∈ l.Mb ^ max j j₀, ∃ u ∈ hatA S T (tens (stdL D.host.E S.rank) (latG T g)),
      incA D (s : D.host.E) • finW S T (Y q) = (2 * N) • u := fun s hs => by
    obtain ⟨u, hu, eu⟩ := hj _ (le_max_left _ _) s hs
    exact ⟨_, finW_mem hu, by rw [inc_smul_finW, eu, finW_nsmul]⟩
  have hbar : cA D (incA D (t : D.host.E)) = incA D (H.bar t : D.host.E) := by rw [H.bar_eq]; rfl
  refine heis_congr (σ := incA D (s : D.host.E)) (τ := incA D (t : D.host.E)) (k := k) (M := l.M)
    (char_hatA C hΛ hL) hf ?_ (fun u hu => (smul_mem_of_int hΛ ?_ hu).1) f5 (nsmul_mem_of_le hk' f3) ?_ ?_ ?_ ?_
  · have := congrArg ((incA D).comp (algebraMap (𝓞 D.host.E) D.host.E)) est
    rwa [RingHom.map_add, RingHom.map_mul, map_natCast, RingHom.map_one] at this
  · exact AddSubgroup.subset_closure ⟨1, intAf_one, t, rfl⟩
  · obtain ⟨u, hu, eu⟩ := g1 s hs
    exact ⟨_, nsmul_mem hu l.M, by rw [eu, mul_nsmul']⟩
  · obtain ⟨u, hu, eu⟩ := g2 s hs
    exact ⟨_, nsmul_mem_of_le hN' hu, by rw [eu, mul_nsmul']⟩
  · rw [hbar]
    exact g1 _ ht
  · obtain ⟨u, hu, eu⟩ := g2 _ ht
    obtain ⟨c, rfl⟩ := hN
    refine ⟨_, nsmul_mem (nsmul_mem_of_le hk' hu) c, ?_⟩
    rw [hbar, eu, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul']
    congr 1
    ring
end GlobalTheory.OneMapRef.Term
