-- Prove2me | solution 1 for GlobalTheory.CosetOrth.ip_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:14:08.512588+00:00
-- url     : https://prove2.me/submissions/7cbb7bef-9271-4f6e-9e51-c0fd0a61b6b2

import Mathlib
import Definitions.hex_6f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IpEqZeroOfHeisEigen
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFinitePointReadsClassicalTranslationStatement
import Definitions.hex_06.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerStandardToSkewMemThetaSpace
import Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulConjSmul
import Definitions.hex_7f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecMemThetaSpace
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartRationalTensorZeroAtPrimeIffPlaceIdem
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRationalHomPointsIdealCompletionStatement
import Definitions.hex_20.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowIntegralCompletedHomLatticeStatement
import Definitions.hex_5e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfCompletedLatticeSelfDualRankOneStatement
import Definitions.hex_42.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharTraceUnitBlockTrivialOfMovesStatement
import Definitions.hex_7c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedOneSubLeOfMovesIdealCompletionStatement
import Definitions.hex_b8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedFiniteUnitaryLeOneOffOpenSubsetStatement
import Definitions.hex_96.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIdealIntegralFiniteAdelesOfMemCompletionStatement
import Definitions.hex_74.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePlaceValuationCountUnderStatement
import Definitions.hex_9d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFinitePointCongrOneOfInvConjCongrStatement
import Definitions.hex_03.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVectorOrthogonalTranslateFinitePoint
import Theorems.hex_4c.hex_f5.Thm_GlobalTheory_CosetOrth_exists_read_of_wd
import Theorems.hex_51.hex_71.Thm_GlobalTheory_CosetOrth_heis_two_finPt
import Theorems.hex_0a.hex_43.Thm_GlobalTheory_CosetOrth_heis_two_hatPt
import Theorems.hex_68.hex_24.Thm_GlobalTheory_CosetOrth_mem_YYl_skew
import Theorems.hex_82.hex_3f.Thm_GlobalTheory_CosetOrth_mem_of_char_eq
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_CosetOrth_actO_two
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_13.hex_95.Thm_GlobalTheory_CosetOrth_ip_eq_zero_of_heis_eigen
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_b1.hex_8c.Thm_GlobalTheory_FunObj_CosetTheta_conj_ne_bot
import Theorems.hex_0e.hex_0e.Thm_GlobalTheory_FunObj_SqNum_IsMinPol_ne_zero
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_0b.hex_89.Thm_GlobalTheory_NormExact_IsScale_ne_zero
import Theorems.hex_1b.hex_37.Thm_GlobalTheory_RowClaim_FormulaAt_ne_zero
import Theorems.hex_05.hex_b1.Thm_GlobalTheory_SeeSaw_Resc_heisO_smul
import Theorems.hex_fe.hex_42.Thm_GlobalTheory_SkewLatSelfDual_skewLat_SD
import Theorems.hex_4d.hex_8c.Thm_GlobalTheory_SkewTheta_iop_mem_thSp
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_Square_Sq_Twisted_ne_zero
import Theorems.hex_e2.hex_57.Thm_GlobalTheory_ThetaAllChar_heisO_smul
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ab.hex_e6.Thm_GlobalTheory_WeilChange_heisO_smul
import Theorems.hex_b3.hex_6a.Thm_PI_UnitaryGroupMassFormula_LCG_ChooseW_scale
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory.SqTop (modT)
open GlobalTheory.BottomIPData (sfB)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat IsFockVec IsSphOff volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip)
open GlobalTheory.Core.Rk.IP (openOff integrand wcoef)
open GlobalTheory.StdLoc (glVol blockIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormRatio
open scoped nonZeroDivisors
open Formalism.MainNotions.TaylorLogMetric (VC tor0 Th La Iop YYl U al)
open Formalism.MainNotions.StandardLatticesGL3 (stdL pt Wd wdPh La0)
open GlobalTheory.SplitScalar
noncomputable section
open GlobalTheory GlobalTheory.CosetOrth
variable {D : D7}
namespace GlobalTheory.CosetOrth
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {a d : ℕ} (hS : S.rank = a) (hT : T.rank = d)
    {δ : ℂ} {r : D.host.E} (h : Setup ψ θ S T ⊤ δ r) {χS χT : (AE D)ˣ →* Circle} {om : GlobalTheory.Core.Rk.IP.WRep S T}
    (hω : IsWeilDatumO ψ S T χS χT om) {e0 : VC D a d → ℂ} (he0 : e0 ∈ Th D (tor0 D ⊤ δ) (stdL D a) (stdL D d))
    {𝔪 : Ideal (𝓞 D.host.E)} {Sf : Finset (FinPl D)} (hG : GoodMod D 𝔪 Sf) {LB : Lat T} (hLB : IsSelfDualC T LB)
    (hY : ∀ z : Matrix (Fin d) (Fin a) D.host.E,
      finPt hS hT r z ∈ (latO S T (stdLat S) LB fun _ => True) → z ∈ YYl D (stdL D a) (stdL D d))
    {o : ℕ} (ho : o + a ≤ d) {c : ℂ} (hc : c ≠ 0) {φ : WO S T → ℂ}
    (hφ : Reads ψ θ hS hT ⊤ δ r (c • Wd D (tor0 D ⊤ δ) (pt D (tor0 D ⊤ δ) δ (unitBlock D o a d))
      (Iop D (tor0 D ⊤ δ) (La0 D (tor0 D ⊤ δ) a d) (La D (tor0 D ⊤ δ) (stdL D a) (skewLat D 𝔪 d)) e0)) φ)
    {ν : Measure (WO S T)} {𝓕 : Set (WO S T)} (hν : IsCovolOne (ratL T S) ν 𝓕)
    {g : GA D S} {y : Formalism.MainNotions.StandardLatticesGL3.GA D a} (hg : GlobalTheory.BotFormula.IsFinPt S g y)
    (hg' : GlobalTheory.BotFormula.IsFinPt S g⁻¹ y⁻¹) (hy : g ∈ openOff S (stdLat S) Sf) (hn : ¬ (y ∈ intG D a ∧ CongOne D 𝔪 y)) :
    ip S T ν 𝓕 (om (g, 1) φ) φ = 0 := by
  subst hS hT
  have hr : r ≠ 0 := h.scale.ne_zero top_ne_bot
  obtain ⟨c', φ₁, hφ₁, e⟩ := exists_read_of_wd h hc _ hφ
  have hI : skewId D 𝔪 ≠ 0 := div_ne_zero (FractionalIdeal.coeIdeal_ne_zero.2 hG.1)
    (FractionalIdeal.coeIdeal_ne_zero.2 (GlobalTheory.FunObj.CosetTheta.conj_ne_bot hG.1))
  have hth := GlobalTheory.SkewTheta.iop_mem_thSp D δ h.crv e0 he0 𝔪 (GlobalTheory.SkewLatSelfDual.skewLat_SD hG.1 _)
  have eig : ∀ u : WO S T, HatPt r (skewId D 𝔪) u → heisO ψ S T (2 • u) φ =
      ψ (symplO S T (2 • u) (finPt (S := S) (T := T) rfl rfl r (unitBlock D o S.rank T.rank))) • φ := fun u hu => by
    have h1 := heis_two_hatPt hr hI hφ₁.1 (fun z hz => heis_two_finPt h hth hφ₁ (mem_YYl_skew hz)) hu
    rw [e, heisO_smul, heisO_comm, h1, smul_comm]
  by_contra hne
  refine hn (mem_of_char_eq h.std h.gS h.gT hr hG hLB hY ho hg hg' hy fun u hu hu' => ?_)
  by_contra hd
  refine hne (ip_eq_zero_of_heis_eigen h.std hν (hω.om_pres _ _ hφ.1) hφ.1 (actO S T g 1 (2 • u)) ?_ ?_ (h.std.1.2.1 _) hd)
  · rw [← hω.om_heis _ _ _ _ hφ.1, eig u hu, map_smul]
  · rw [actO_two]; exact eig _ hu'
end GlobalTheory.CosetOrth
