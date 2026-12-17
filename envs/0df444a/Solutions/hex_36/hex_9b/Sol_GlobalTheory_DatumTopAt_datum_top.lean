-- Prove2me | solution 1 for GlobalTheory.DatumTopAt.datum_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:34:10.355477+00:00
-- url     : https://prove2.me/submissions/10f3b4f3-e80d-4611-9ec8-ee8723bafcb1

import Mathlib
import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_f8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaAtSeesawProductDatumEqVacuumCombinationsStatement
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_67.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixSupportedSplitPlaceOfIsHalfConjSum
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_a6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLatticeVacuumOfCarriesLatticeCompletions
import Definitions.hex_8f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentTopSelfDualStatement
import Definitions.hex_c2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentTopStepVectorStatement
import Definitions.hex_81.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawCombinationsCompositeNeZeroOfVacuumStatement
import Definitions.hex_1b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentDataTopStep
import Theorems.hex_00.hex_a2.Thm_P2M_GlobalTheory_DatumTopAt_combAt_mono__d6c017d28f26
import Theorems.hex_ef.hex_5c.Thm_P2M_GlobalTheory_DatumTopAt_vac_mono__afb8987b19b1
import Theorems.hex_6c.hex_1f.Thm_GlobalTheory_DatumTopAt_locPl_combAt
import Theorems.hex_e9.hex_66.Thm_GlobalTheory_DatumTopAt_comm_list
import Theorems.hex_62.hex_11.Thm_GlobalTheory_DatumTopAt_comp_list
import Theorems.hex_53.hex_74.Thm_GlobalTheory_DatumTopAt_latV_eq_of_moves
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_b5.hex_08.Thm_Formalism_G0_TopsWeightFunctionBounds_comb
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ad.hex_98.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_inj
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1d.hex_a8.Thm_GlobalTheory_BigOn_CoreTies_inj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ac.hex_e2.Thm_GlobalTheory_T_descent_top_self_dual
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_T_descent_top_step_vector
import Theorems.hex_e8.hex_f4.Thm_GlobalTheory_T_seesawCombinations_composite_ne_zero_of_vacuum
import Theorems.hex_0b.hex_82.Thm_GlobalTheory_T_thetaAt_seesawProductDatum_eq_vacuumCombinations
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.LocMod GlobalTheory.MiS ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Fam
noncomputable section
open GlobalTheory GlobalTheory.DatumTopAt
namespace GlobalTheory.DatumTopAt
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : Formalism.MainNotions.G.Inst D L) (Gl : Formalism.MainNotions.G.LatInst D) (Kc : Formalism.MainNotions.G.Consts) (Yd : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl Kc Yd cX) (W : RealPack ex) (u : D.what₂.Word) (f : FamCh W u), PkHyp W → f.RowOK → ∀ v : VCom f.c, v.Is → VTie f v → ∀ (n : ℕ) (G : Fin n → GLoc v) (pl : Fin n ≃ (pk W).Pg), GPin G → GRead f G pl → ∀ j (h : j + 2 * 0 + 2 = D.R.m), ∀ d₀, IsDG W (j + 1) (pk W).MX (pk W).ΛX (pk W).βX (vacT (pk W) j h) d₀ → ∃ (M : GlobalTheory.FinPl.Lat (Yc D (j + 1))) (M' : GlobalTheory.FinPl.Lat D.sp.X') (o' : WO (Yc D (j + 1)) D.sp.X' →₀ ℂ), IsSelfDualC (Yc D (j + 1)) M ∧ IsSelfDualC D.sp.X' M' ∧ GlobalTheory.FinPl.CombAt (· ∈ v.gP) o' ∧ GlobalTheory.FinPl.Vac f.c.ψ _ _ M M' (· ∈ v.gP) (omT (pk W) W.P.A3.A.μ0 j h (f.g.b (j + 1), f.g.bT) (vacT (pk W) j h)) ∧ GlobalTheory.FinPl.Vac f.c.ψ _ _ (v.N (j + 1)) v.NT (· ∈ v.gP) (comb f.c.ψ _ _ o' (omT (pk W) W.P.A3.A.μ0 j h (f.g.b (j + 1), f.g.bT) (vacT (pk W) j h))) ∧ ((omT (pk W) W.P.A3.A.μ0 j h (f.g.b (j + 1), f.g.bT) (vacT (pk W) j h)) ≠ 0 → comb f.c.ψ _ _ o' (omT (pk W) W.P.A3.A.μ0 j h (f.g.b (j + 1), f.g.bT) (vacT (pk W) j h)) ≠ 0) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ d, IsDG W (j + 1) (pk W).MX (pk W).ΛX (pk W).βX (vacT (pk W) j h) d → omT (pk W) W.P.A3.A.μ0 j h (f.g.b (j + 1), f.g.bT) (comb f.c.ψ _ _ d (vacT (pk W) j h)) = κ • comb f.c.ψ _ _ (v.eGT j h) (comb f.c.ψ _ _ o' (omT (pk W) W.P.A3.A.μ0 j h (f.g.b (j + 1), f.g.bT) (vacT (pk W) j h))) := by
  intro D L hT Gi Gl Kc Yd cX ex W u f hPk hRow v hv hVT n G pl hGP hGR j h d₀ hd₀
  have hψ : IsStdChar D (pk W).ψ (-1) := hd₀.2.1.1
  obtain ⟨hΛ, hΛX, M, hM, hMv, hg0⟩ := GlobalTheory.T.descent_top_self_dual D L hT Gi Gl Kc Yd cX ex W u f hPk hRow v hv hVT j h d₀ hd₀
  obtain ⟨Lp, κ, hκ, hq, hint, heGT, hdat⟩ := GlobalTheory.T.descent_top_step_vector D L hT Gi Gl Kc Yd cX ex W u f hPk hRow v hv hVT n G pl hGP hGR
    j h d₀ hd₀ hΛ hΛX M hM hMv
  have hNT : v.NT = f.g.LT := hVT.bT.2
  have hLT : IsSelfDualC D.sp.X' f.g.LT := hNT ▸ hv.sdT
  have hinj : Function.Injective fun i => (Lp i).q.v := fun i i' e => hGP.inj ((hq i).symm.trans (e.trans (hq i')))
  generalize hg : omT (pk W) W.P.A3.A.μ0 j h (f.g.b (j + 1), f.g.bT) (vacT (pk W) j h) = g₀ at hg0 hdat ⊢
  have hcomb : ∀ i, GlobalTheory.FinPl.CombAt (· = (Lp i).q.v) (Lp i).o ∧ GlobalTheory.FinPl.CombAt (· = (Lp i).q.v) (Lp i).e :=
    fun i => locPl_combAt (Lp i)
  have hplace : ∀ i, (Lp i).q.v ∈ v.gP := fun i => (hGP.places _).2 ⟨i, hq i⟩
  have hoP : ∀ i, GlobalTheory.FinPl.CombAt (· ∈ v.gP) (Lp i).o := fun i =>
    combAt_mono' (fun p (hp : p = (Lp i).q.v) => hp ▸ hplace i) (hcomb i).1
  obtain ⟨o', ho', ho'eq⟩ := comp_list (ψ := f.c.ψ) (S := Yc D (j + 1)) (T := D.sp.X') hψ (· ∈ v.gP) (fun i => (Lp i).o) hoP
    (List.finRange n)
  obtain ⟨F₀, hF₀, hF₀t, -⟩ := hdat d₀ hd₀
  have hoff : ∀ p, (∀ i, p ≠ (Lp i).q.v) → GlobalTheory.FinPl.latV (Yc D (j + 1)) (v.N (j + 1)) (· = p) =
      GlobalTheory.FinPl.latV (Yc D (j + 1)) M (· = p) ∧ GlobalTheory.FinPl.latV D.sp.X' v.NT (· = p) = GlobalTheory.FinPl.latV D.sp.X' f.g.LT (· = p) := by
    intro p hp
    have hpg : p ∉ v.gP := fun hm => by
      obtain ⟨i, hi⟩ := (hGP.places p).1 hm
      exact hp i (hi.trans (hq i).symm)
    exact ⟨latV_eq_of_moves (hv.sd (j + 1) (by omega)).1 hM.1
      (hVT.moves (j + 1) (by omega) (· = p) fun p' (hp' : p' = p) => hp' ▸ hpg) (hMv _), by rw [hNT]⟩
  have hNvac := (GlobalTheory.T.thetaAt_seesawProductDatum_eq_vacuumCombinations D f.c.ψ hψ _ _ M f.g.LT hM hLT n Lp hinj g₀ F₀ hg0 hF₀ hF₀t).2 (v.N (j + 1)) v.NT
    (hv.sd (j + 1) (by omega)) hv.sdT hint hoff
  have hre := comm_list hψ (fun i => (Lp i).q.v) hinj (fun i => (Lp i).o) (fun i => (Lp i).e) (fun i => (hcomb i).1)
    (fun i => (hcomb i).2) (List.finRange n) (List.nodup_finRange n)
  have hth : IsThetaFunO f.c.ψ (Yc D (j + 1)) D.sp.X' (comb f.c.ψ _ _ o' g₀) := by
    rw [ho'eq]; exact hNvac.1
  have hkey : ∀ F, IsThetaAt f.c.ψ (symplO (Yc D (j + 1)) D.sp.X') (heisO f.c.ψ (Yc D (j + 1)) D.sp.X') (∑ i, (Lp i).q.e)
      (latO (Yc D (j + 1)) D.sp.X' (M : Set _) (f.g.LT : Set _) fun _ => True) 1 g₀ (prodDat Lp) F →
      IsThetaFunO f.c.ψ (Yc D (j + 1)) D.sp.X' F → F = comb f.c.ψ _ _ (v.eGT j h) (comb f.c.ψ _ _ o' g₀) := by
    intro F hF hFt
    rw [(GlobalTheory.T.thetaAt_seesawProductDatum_eq_vacuumCombinations D f.c.ψ hψ _ _ M f.g.LT hM hLT n Lp hinj g₀ F hg0 hF hFt).1, hre, heGT _ hth, ho'eq]
  refine ⟨M, f.g.LT, o', hM, hLT, ho', vac_mono' _ hg0, ?_, ?_, κ, hκ, ?_⟩
  · rw [ho'eq]; exact vac_mono' _ hNvac
  · intro hne
    rw [ho'eq]
    exact GlobalTheory.T.seesawCombinations_composite_ne_zero_of_vacuum D f.c.ψ hψ _ _ M f.g.LT hM hLT n Lp hinj g₀ hg0 hne
  · intro d hd
    obtain ⟨F, hF, hFt, heq⟩ := hdat d hd
    rw [heq, hkey F hF hFt]
end GlobalTheory.DatumTopAt
