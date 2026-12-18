-- Prove2me | solution 1 for GlobalTheory.TwV.Xc.PtOrd.len_bases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T23:39:08.318914+00:00
-- url     : https://prove2.me/submissions/bb66468f-17e7-41c4-beb3-996e0352c7b1

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_85.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepChartsPlacesFirstFactorEqStepZeroStatement
import Definitions.hex_cb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePointDetNormOneOrderEqNegLength
import Theorems.hex_20.hex_dc.Thm_GlobalTheory_TwV_Xc_PtOrd_latAt_bases
import Theorems.hex_2d.hex_cf.Thm_Formalism_BasicNotions_DGamMink_padicValNat
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_e6.hex_77.Thm_Formalism_L2_Col_DecoSet_SameOn_smul
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_d4.hex_45.Thm_Formalism_L2_G_Pend_lenLat_colSpan
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_2d.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_zero
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_4a.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_zero
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_61.hex_ce.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_zero
import Theorems.hex_12.hex_ef.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_zero
import Theorems.hex_c1.hex_8e.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_zero
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_dd.hex_cd.Thm_GlobalTheory_LatticeStabLocal_IsComb_smul
import Theorems.hex_b2.hex_15.Thm_PI_WADVR_Sm_zero
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.PtOrd
open Formalism.L2.KerInert.SecondKernelInstances
variable {D : D7} {u : D.what₂.Word} {w : D.what₂.places.Pl} {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)}
  [Fact (D.what₂.places.resChar w).Prime] {Fl : Fills (D.gat u w h)} {Lv : Levels Fl} (Ch : Chain Lv)
  (std : ∀ v, Std (D.what₂.places.resChar w) ((D.gat u w h).P.n' v) (D.gat u w h).P.m Fl.t Fl.mm Fl.c (D.gat u w h).P.r
    (Fl.TT v) (Fl.a v) (Fl.b v) ((D.gat u w h).P.lam0 v) (Fl.w v))
  (vp : (D.gat u w h).O) (unif : Irreducible vp) (eO : ℕ)
  (eO_spec : Associated ((D.what₂.places.resChar w : ℕ) : (D.gat u w h).O) (vp ^ eO)) (dG : ℕ → ℕ)
  (dG_spec : ∀ j ≤ Fl.mm, ∀ (c : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
    padicValNat (D.what₂.places.resChar w) (Nat.card {γ : (Lv.lev j c).Γ // (Lv.lev j c).smul γ L = L}) ≤ dG j)
  (om : ∀ v, OmBasis (D.what₂.places.resChar w) ((D.gat u w h).P.n' v))
  {μ : D.what₂.Tup} {Tw : TwForms D} (I : CmpJIn Tw u μ w h Lv)
  {n0 : ℕ} (A0 : LocAt D.host.F D.host.E n0 (D.gat u w h)) (J0 : Matrix (Fin n0) (Fin n0) D.host.E)
  (Lb0 : Submodule (𝓞 D.host.E) (Fin n0 → D.host.E))
  (Uloc0 : ∀ v : HeightOneSpectrum (𝓞 D.host.F), Subgroup (GL (Fin n0) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F)))
namespace GlobalTheory.TwV.Xc.PtOrd
theorem _root_.solution (j : ℕ) (Lt : ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj j).Tup) (hL : ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj j).IsLatTup Lt) (v : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pl) :
    len (sysAt Ch std vp unif eO eO_spec dG dG_spec om) v j Lt = -ordP ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).G.P.W v) (D.what₂.places.resChar w)
      ((Matrix.GeneralLinearGroup.det (basesAt Ch std vp unif eO eO_spec dG dG_spec om j Lt v) : _ˣ) : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).G.P.Qq v) := by
  have hS := (sysAt Ch std vp unif eO eO_spec dG dG_spec om).G.P.setting v
  have := hS.frac_alt
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  cases j with
  | zero =>
    unfold len
    show lenLat ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).G.P.W v) (D.what₂.places.resChar w) ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).latAt v 0 Lt) = _
    rw [latAt_bases Ch std vp unif eO eO_spec dG dG_spec om 0 Lt hL v,
      lenLat_colSpan hS.p_unif _ ((Matrix.isUnit_iff_isUnit_det _).1 (basesAt Ch std vp unif eO eO_spec dG dG_spec om 0 Lt v).isUnit)]
  | succ i =>
    unfold len
    show lenLat ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).G.P.W v) (D.what₂.places.resChar w) ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).latAt v (i + 1) Lt) = _
    rw [latAt_bases Ch std vp unif eO eO_spec dG dG_spec om (i + 1) Lt hL v,
      lenLat_colSpan hS.p_unif _ ((Matrix.isUnit_iff_isUnit_det _).1 (basesAt Ch std vp unif eO eO_spec dG dG_spec om (i + 1) Lt v).isUnit)]
end GlobalTheory.TwV.Xc.PtOrd
