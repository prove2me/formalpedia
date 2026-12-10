-- Prove2me | solution 1 for GlobalTheory.CentralLevelMove.short_central_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T10:48:41.464877+00:00
-- url     : https://prove2.me/submissions/aea235fe-5963-4f91-b48e-18c6cf398a09

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_1c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseRatAtOfPhaseOne
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuples
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCore
import Definitions.hex_eb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstUpToCenter
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Definitions.hex_25.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDetOfMemSt
import Definitions.hex_6d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupLevelStructureActionFixedRuns
import Definitions.hex_85.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLevelChangeActionOnCuspForms
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Definitions.hex_2d.hex_cc.Def_Formalism_LocalToGlobal_ProjectiveLattices_I2AtFramePointsAlpha
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionShortThetaSeriesRootOfUnityMul
import Definitions.hex_1f.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeTransferRankOne
import Definitions.hex_27.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortCentralMove
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_CentralLevelMove_isRightMul_of_symm
import Theorems.hex_fa.hex_b4.Thm_GlobalTheory_CentralLevelMove_exists_const_n
import Theorems.hex_bc.hex_fd.Thm_GlobalTheory_CentralLevelMove_phi_smul_rule
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_e5.hex_eb.Thm_Formalism_IndefR_FWT_res_embLL
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_1f.Thm_Formalism_L2_Pj_liftLa_spec
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_2b.hex_41.Thm_GlobalTheory_FieldBCModel_alg_eq
import Theorems.hex_4b.hex_91.Thm_GlobalTheory_FormTies_exists_isLevAct
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_7f.hex_7a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeckeTransferRankOne_rank_Vc
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_fe.hex_ff.Thm_GlobalTheory_LevelActionOnto_quotEquiv_mk
import Theorems.hex_63.hex_af.Thm_GlobalTheory_LevelActionOnto_quotMap_bijective
import Theorems.hex_6c.hex_4d.Thm_GlobalTheory_LevelActionPinned_congr_of_levIs
import Theorems.hex_94.hex_0c.Thm_GlobalTheory_LevelAction_latEmb_iotaW
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a2.hex_29.Thm_GlobalTheory_OneMapAllCompare_actLev_congr
import Theorems.hex_b7.hex_67.Thm_GlobalTheory_PinnedData_latEmb_iotaW
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_5f.hex_af.Thm_GlobalTheory_TraceLattice_exists_rightMul
import Theorems.hex_37.hex_62.Thm_GlobalTheory_TraceLattice_latEmb_iotaW
import Theorems.hex_43.hex_c4.Thm_GlobalTheory_TraceLattice_twistTrivial_of_runPin
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.CentralLevelMove
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : Full D) [Algebra T.J.Q.c.F D.what₂.LL] (R : RealDat D A T.J.Q.c.F) (F : Face D A) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (fw : FWTie T.J R κ v₀) (O : ∀ i, OMDat T.J.toCore R i Unit (fun _ => A.μ0)) (hT : LawsFull T), GlobalTheory.Hk3.Core R F → ∀ (i : Fin D.R.m), OMPins T.J R κ v₀ O i → R.LUnif → IoExt R → OneMapRow0 T.J R κ v₀ O i → PhaseTie T.J R κ v₀ O (fun _ => 1) i → GlobalTheory.OneMapAll.ClassSumsSpan (O i) (κ i) → ∀ (v : HeightOneSpectrum (𝓞 D.what₂.LL)), v ∈ R.twPl → R.tup_mu_on → QGuard R → GlobalTheory.FinalJoin2.FieldOK0 D (ownAt D v) → Formalism.L2.Host.ValLL0 D R.C → (∀ x, (((R.C.delAt (Formalism.EigenvalueLevelCeiling.plc v)).1 x : ℂˣ) : ℂ) ∈ D.what₂.embLL.range) → T.J.Q.l.Mb = ∏ PP ∈ R.Pg, PP.asIdeal → RunPin (T := T) R i (κ i).n v (ownAt D v) → ∀ (ℓ : G → (LaMod (T.Q.Dw ((i : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((i : ℕ) + 1)) T.Q.l)), LevelPin (T := T) R i ℓ → ActionPin (T := T) (R := R) hT.p fw i ℓ → ∀ χ ξR ω φ, KerDat R i (R.C.delAt (Formalism.EigenvalueLevelCeiling.plc v)) χ ξR (placesOver R (R.mu v) (ownAt D v)) ω φ → ∀ (Λ : GenLat D.host.E (Vc D i).rank) (h : GA D (Vc D i)), SplitOffBad (Vc D i) (badN D * (T.dδ ((i : ℕ) + 1) (Vc D i).rank).l₂.M) h → (∀ w, w ∈ Λ.La ↔ (fun b => star (w b)) ∈ Bridge.hLat (Vc D i) (fin (Vc D i) h)) → ∀ (N : ℕ) (x₀ : Fin (Vc D i).rank → (T.Q.Dw ((i : ℕ) + 1)).La) (P : MvPolynomial (LtN (T.Q.Dw ((i : ℕ) + 1)) (Vc D i).rank) T.Q.c.F) (y : VsV D i (O i).c'.F), Λ.Unimod → Λ.TrivAt (badN D) → Λ.TrivAt (T.dδ ((i : ℕ) + 1) (Vc D i).rank).l₂.M → Λ.LevOK N (T.dδ ((i : ℕ) + 1) (Vc D i).rank).l₂.M → AdmX (l := T.Q.l) true x₀ → P ∈ harmL (Dw := T.Q.Dw ((i : ℕ) + 1)) T.Q.c Λ (wtA (κ i)) → (O i).io y = MvPolynomial.map (incF T.J.toCore.Q.c (O i).c' (O i).hle) P → ∀ (cc : (T.J.U ((i : ℕ) + 1) (O i).s0).Comp → ℂ) (ka : ℂ) (δ : ℤˣ) (c0 : ℂ), GlobalTheory.AdTh.CcIs R.θ (Vc D i) (Wc D i) (rank_Wc i) (T.J.U ((i : ℕ) + 1) (O i).s0) (O i).dict (O i).mu (T.J.x₀ ((i : ℕ) + 1) (O i).s0) (R.ωP i A.μ0) (R.vacP i) cc → GlobalTheory.PtId.IoAt (O i) (v₀ i (sg0 D A)) ka → GlobalTheory.PtId.ClsAt R i (iotaW T.J i) δ → GlobalTheory.PtId.CovAt (O i) c0 → ‖ka‖ = 1 → ‖c0‖ = 1 → ∀ z ∈ Subgroup.center G, ∃ (x' : Fin (Vc D i).rank → (T.Q.Dw ((i : ℕ) + 1)).La) (ε : D.what₂.LL), AdmX (l := T.Q.l) true x' ∧ IsIntegral ℤ ε ∧ ∀ F₀ : (recB hT.p.toLawsCore).Cusp ((i : ℕ) + 1) (κ i), IsShortRule (T.Q.Xo ((i : ℕ) + 1)) T.Q.c (T.dδ ((i : ℕ) + 1) (Vc D i).rank) Λ N x₀ P ((F₀).1 : T.R ((i : ℕ) + 1)) → ∃ F₁ : (recB hT.p.toLawsCore).Cusp ((i : ℕ) + 1) (κ i), IsShortRule (T.Q.Xo ((i : ℕ) + 1)) T.Q.c (T.dδ ((i : ℕ) + 1) (Vc D i).rank) Λ N x' P ((F₁).1 : T.R ((i : ℕ) + 1)) ∧ ∀ (cst : (T.J.U ((i : ℕ) + 1) (O i).s0).Comp → ℂ) (g : GA D (Wc D i)), (O i).phi cst (actLev T.J.toCore.Q.c (O i).lev2 z⁻¹ ((F₀).1 : T.R ((i : ℕ) + 1))) g = D.what₂.embLL ε * (O i).phi cst ((F₁).1 : T.R ((i : ℕ) + 1)) g := by
  intro D G _ _ Pl0 T0 A T _ R F κ v₀ fw O hT hc i hOP _ _ _ _ _ v _ _ _ _ _ _ hMb hRP ℓ _ _ χ ξR ω φ _ Λ h _ _ N x₀ P y
    h1 h2 h3 h4 ha₀ hP _ cc ka δ c0 _ _ _ _ _ _ z _
  classical
  have hlev : LevIs R i (iotaW T.J i) T.J.Q.l.M (Mfr T.J.Q.l) (O i).lev := hOP.2.lift.lev
  have hι : LatEmb (Wc D i) (iotaW T.J i) := GlobalTheory.TraceLattice.latEmb_iotaW hT i
  have hβ : IsSDFrame (Wc D i) (R.βW i) (R.ΛW i) 1 := hc.lev.βW i
  obtain ⟨h1', hm⟩ := GlobalTheory.LevelActionPinned.congr_of_levIs R i hι hβ hMb hlev
  have hbij : Function.Bijective (GlobalTheory.LevelActionOnto.quotMap T.J.Q.l.Mb ((O i).lev z⁻¹)) := by
    refine GlobalTheory.LevelActionOnto.quotMap_bijective _ _ ((O i).lev z) (fun a => ?_) (fun a => ?_)
    · have e1 := hm z⁻¹ z a
      have e2 := h1' a
      rw [inv_mul_cancel] at e1
      have := Submodule.sub_mem _ e2 e1
      rwa [sub_sub_sub_cancel_left] at this
    · have e1 := hm z z⁻¹ a
      have e2 := h1' a
      rw [mul_inv_cancel] at e1
      have := Submodule.sub_mem _ e2 e1
      rwa [sub_sub_sub_cancel_left] at this
  set γ := GlobalTheory.LevelActionOnto.quotEquiv T.J.Q.l.Mb ((O i).lev z⁻¹) with hγ
  have hspec : ∀ a, liftLa γ a - (O i).lev z⁻¹ a ∈
      T.J.Q.l.Mb • (⊤ : Submodule (𝓞 D.host.E) (T.J.Q.Dw ((i : ℕ) + 1)).La) := fun a => by
    rw [← Submodule.Quotient.eq]
    have := liftLa_spec γ a
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at this
    rw [this]
    exact GlobalTheory.LevelActionOnto.quotEquiv_mk _ _ hbij a
  have hA : T.J.Q.l.A = 1 := hT.j.pins.2.1.2
  have hact_eq : actLev (Xo := T.J.Q.Xo ((i : ℕ) + 1)) T.J.Q.c (levFull (T.J.Q.Dw ((i : ℕ) + 1)) T.J.Q.l) γ =
      actLev T.J.toCore.Q.c (O i).lev2 z⁻¹ := by
    have e1 : actLev (Xo := T.J.Q.Xo ((i : ℕ) + 1)) T.J.Q.c (levFull (T.J.Q.Dw ((i : ℕ) + 1)) T.J.Q.l) γ =
        actLev (Xo := T.J.Q.Xo ((i : ℕ) + 1)) T.J.Q.c
          (fun _ : Unit => levFull (T.J.Q.Dw ((i : ℕ) + 1)) T.J.Q.l γ) () := rfl
    have e2 : actLev (Xo := T.J.Q.Xo ((i : ℕ) + 1)) T.J.Q.c (O i).lev2 z⁻¹ =
        actLev (Xo := T.J.Q.Xo ((i : ℕ) + 1)) T.J.Q.c (fun _ : Unit => (O i).lev2 z⁻¹) () := rfl
    rw [e1, e2, GlobalTheory.OneMapAllCompare.actLev_congr (lev' := fun _ : Unit => (O i).lev2 z⁻¹) T.J.Q.c hA
      (fun _ a => hspec a)]
  have hnV : (κ i).n = D.R.nV := (fw.kap i (D.eTau.symm 1)).2.2
  have hnV' : (Vc D i).rank = D.R.nV := (GlobalTheory.IndefiniteRowSideFullHecke.HeckeTransferRankOne.rank_Vc i).1
  have hxi := GlobalTheory.TraceLattice.twistTrivial_of_runPin hT hRP
  obtain ⟨u, hu0, H⟩ := GlobalTheory.CentralLevelMove.exists_const_n T hT (inR_succ i) hxi (w := κ i) (hnV.trans hnV'.symm) hnV' γ
  obtain ⟨x', hx'r, ha'⟩ := GlobalTheory.TraceLattice.exists_rightMul γ.symm ha₀
  have hx' : IsRightMul γ x' x₀ := GlobalTheory.CentralLevelMove.isRightMul_of_symm hx'r
  obtain ⟨act, hact⟩ := GlobalTheory.FormTies.exists_isLevAct D T.toTop hT.p ((i : ℕ) + 1) (inR_succ i) (κ i) Unit (fun _ => γ)
  have e0 : ∀ y, D.what₂.embLL (algebraMap T.J.Q.c.F D.what₂.LL y) = T.J.σ₀ y :=
    RingHom.congr_fun (res_embLL T.J fw.alg_eq fw.laws.pins.2.2.1)
  have hsI : IsIntegral ℤ (show T.J.Q.c.F from (u : T.Q.c.F)) := NumberField.RingOfIntegers.isIntegral_coe u
  refine ⟨x', algebraMap T.J.Q.c.F D.what₂.LL (show T.J.Q.c.F from (u : T.Q.c.F)), ha',
    hsI.algebraMap, fun F₀ hF₀ => ?_⟩
  obtain ⟨f', hf', he⟩ := H Λ N P x₀ x' F₀.1 h1 h2 h3 h4 hP hx' ha₀ ha' (cutR_le T.C _ _ F₀.2).1 hF₀
  have hmem : (u : T.Q.c.F)⁻¹ • ((act () F₀).1 : T.R ((i : ℕ) + 1)) ∈ cutR T.C ((i : ℕ) + 1) (κ i) :=
    Submodule.smul_mem _ _ (act () F₀).2
  let F₁ : (recB hT.p.toLawsCore).Cusp ((i : ℕ) + 1) (κ i) := ⟨_, hmem⟩
  have hF₁ : (F₁.1 : T.R ((i : ℕ) + 1)) = f' := by
    show (u : T.Q.c.F)⁻¹ • ((act () F₀).1 : T.R ((i : ℕ) + 1)) = f'
    rw [hact () F₀]
    change (u : T.Q.c.F)⁻¹ • GlobalTheory.TraceLattice.mv T.toTop _ γ F₀.1 = f'
    rw [he, smul_smul, inv_mul_cancel₀ hu0, one_smul]
  refine ⟨F₁, hF₁ ▸ hf', fun cst g => ?_⟩
  rw [← hact_eq]
  change (O i).phi cst (GlobalTheory.TraceLattice.mv T.toTop _ γ F₀.1) g = _
  rw [he, hF₁]
  have e3 := GlobalTheory.CentralLevelMove.phi_smul_rule (O i) cst (show T.J.Q.c.F from (u : T.Q.c.F)) f' g
  refine e3.trans ?_
  rw [e0]
end GlobalTheory.CentralLevelMove
