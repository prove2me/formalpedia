-- Prove2me | Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:26:25.074712+00:00
-- url     : https://prove2.me/theorems/f0150e10-7a61-5deb-9a82-6dd72bcc27a7
-- title:
--   Cart Fr Sgn
-- statement:
--   Definitions and structural lemmas for Cart Fr Sgn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CartFrSgn.lean

import Mathlib
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RapidDecayLift
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_a3.hex_a4.Thm_UpperTheory_MU_const
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PairLift
def NoLow (X : ProvA) (p q : ℕ) {r s : ℕ} (lam' : Ix r s → ℚ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ p → i ≤ q → ∀ (MM : GKMod (p - i) (q - i))
    (f : Pol (p - i) (q - i) r s →ₗ[ℂ] TensorProduct ℂ MM.V (X.ds r s lam').HK.V),
    Formalism.BasicNotions.TH.IsIntw (X.fock (p - i) (q - i) r s) MM (X.ds r s lam').HK f → f = 0
structure Rule (X : ProvA) {p q r s : ℕ} (lam : Ix p q → ℚ) (lam' : Ix r s → ℚ) : Prop where
  pos : 1 ≤ p + q
  pos' : 1 ≤ r + s
  par : IsParam lam
  par' : IsParam lam'
  down : Formalism.MainNotions.SchurIrreducible.ARiiiDown X lam lam'
  line : Formalism.MainNotions.SchurIrreducible.ARiiiLine X lam lam'
  low : NoLow X p q lam'
def RulePar (X : ProvA) (S S' : SPar) (aS aT : ℚ) : Prop :=
  ∃ (p q r s : ℕ) (l₁ l₂ l₁' l₂' : List ℚ), l₁.length = p ∧ l₂.length = q ∧ l₁'.length = r ∧ l₂'.length = s ∧
    Rule X (ofBlocks l₁ l₂ : Ix p q → ℚ) (ofBlocks l₁' l₂' : Ix r s → ℚ) ∧
    S = dualPar (signed l₁ l₂ aT) ∧ S' = dualPar (signed l₁' l₂' aS)
def ThetaPar (t : ℕ) (P P' : SPar) (c c' : ℚ) : Prop :=
  ∃ al be ga de : List ℚ, P = signed (al ++ be) (ga ++ de) c ∧
    ((Formalism.MainNotions.SchurIrreducible.DataAR t al be ga de ∧ P' = signed (al ++ block t ++ de) (ga ++ be) c') ∨
      (Formalism.MainNotions.SchurIrreducible.DataARm t al be ga de ∧ P' = signed (al ++ de) (ga ++ block t ++ be) c'))
def PairPar (S S' : SPar) (aS aT : ℚ) : Prop :=
  ∃ (t : ℕ) (P P' : SPar), S = dualPar P ∧ S' = dualPar P' ∧
    ((ThetaPar t P P' aT aS ∧ GlobalTheory.SignedHC.FarFrom aT (((t : ℚ) + 3) / 2) P) ∨ ThetaPar t P' P aS aT)
def partner (t : ℕ) (b : Bool) (c c' : ℚ) (P : SPar) : SPar :=
  (P.image fun x => (x.1 - c + c', if x.1 < c then !x.2 else x.2)) ∪ (TPar.block c' t).image fun x => (x, b)
def GapOver (P : SPar) (h : ℚ) : Prop := ∀ x ∈ P, ∀ y ∈ P, x.2 ≠ y.2 → h < |x.1 - y.1|
def att (c : ℚ) (n : ℕ) : ℚ := if Odd n then c - 1 / 2 else c
variable {D : D7}
structure Inputs (D : D7) (X : ProvA) : Prop where
  chosen : GlobalTheory.Chain.RealIt.ChosenSeries X
  hc : GlobalTheory.Published.HarishChandraModules
  decay : GlobalTheory.Published.CuspRapidDecay
  bridge : GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix.ModelsAreCoverSeries D
  vacChar : GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.VacChar D
  lie : LieFockAll D
  cpt : CompactFockAll D
  dense : FockDense D
  laws : GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.LiftProps D
  const : GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.TowerConstTerm D
  ext : GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.GKExtension D
def IsWeilExp (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (aS aT : D.what₂.Tau → ℚ) (ω : WRep V W) : Prop :=
  ∃ χS χT : (AE D)ˣ →* Circle, IsWeilDatumO ψ V W χS χT ω ∧ ∀ τ, HasInfExp D χS τ (aS τ) ∧ HasInfExp D χT τ (aT τ)
def LowFock (D : D7) (X : ProvA) : Prop :=
  ∀ (S S' : D.what₂.Tau → SPar) (aS aT : D.what₂.Tau → ℚ), (∀ τ, RulePar X (S τ) (S' τ) (aS τ) (aT τ)) →
    ∀ (i : ℕ) (V' W : HSp D) (M' : DSModel W S') (θ : InfFam D) (ψ : AddChar (AF D.host.F) ℂ), IsInfFam θ →
    1 ≤ i → GlobalTheory.IndefiniteRowSideFullHecke.LoweredSignatureVanishing.SigLowered S i V' → ∀ ω' : WRep V' W, IsWeilExp ψ V' W aS aT ω' →
    ∀ (ν : Measure (GA D W)) (𝓕 : Set (GA D W)), ν.IsHaarMeasure → IsFundamentalDomain (GQ W) 𝓕 ν →
    ∀ F ∈ MultT θ M' ∅ 1, ∀ (v : SmT M') (A : Fr V') (f₀ : WO V' W → ℂ), IsVacF ψ θ A (Fr.ofModel M') f₀ → ∀ P,
      Lift.liftInt ν 𝓕 (thetaKO ω') (ptF ψ θ A (Fr.ofModel M') f₀ P) (F v) = 0
def LowAll (D : D7) (X : ProvA) : Prop :=
  ∀ (S S' : D.what₂.Tau → SPar) (aS aT : D.what₂.Tau → ℚ), (∀ τ, RulePar X (S τ) (S' τ) (aS τ) (aT τ)) →
    ∀ (i : ℕ) (V' W : HSp D) (M' : DSModel W S') (θ : InfFam D) (ψ : AddChar (AF D.host.F) ℂ), IsInfFam θ →
    1 ≤ i → GlobalTheory.IndefiniteRowSideFullHecke.LoweredSignatureVanishing.SigLowered S i V' → ∀ ω' : WRep V' W, IsWeilExp ψ V' W aS aT ω' →
    ∀ (ν : Measure (GA D W)) (𝓕 : Set (GA D W)), ν.IsHaarMeasure → IsFundamentalDomain (GQ W) 𝓕 ν →
    ∀ F ∈ MultT θ M' ∅ 1, ∀ (v : SmT M') (f' : WO V' W → ℂ), IsThetaFunO ψ V' W f' →
      Lift.liftInt ν 𝓕 (thetaKO ω') f' (F v) = 0
def CuspAll (D : D7) (X : ProvA) : Prop :=
  ∀ (S S' : D.what₂.Tau → SPar) (aS aT : D.what₂.Tau → ℚ), (∀ τ, RulePar X (S τ) (S' τ) (aS τ) (aT τ)) →
    ∀ (V W : HSp D) (_M : DSModel V S) (M' : DSModel W S') (θ : InfFam D) (ψ : AddChar (AF D.host.F) ℂ), IsInfFam θ →
    ∀ ω : WRep V W, IsWeilExp ψ V W aS aT ω →
    ∀ (ν : Measure (GA D W)) (𝓕 : Set (GA D W)), ν.IsHaarMeasure → IsFundamentalDomain (GQ W) 𝓕 ν →
    ∀ F ∈ MultT θ M' ∅ 1, ∀ (v : SmT M') (f : WO V W → ℂ), IsThetaFunO ψ V W f →
      IsCuspFun V (Lift.liftInt ν 𝓕 (thetaKO ω) f (F v))
def LiftsM (θ : InfFam D) {A B : HSp D} {SA SB : D.what₂.Tau → SPar} (MA : DSModel A SA) (MB : DSModel B SB) {P : Type}
    (ν : Measure (GA D A)) (𝓕 : Set (GA D A)) (K : P → GA D B → GA D A → ℂ) (It : P → SmT MA → SmT MB) : Prop :=
  ∀ F ∈ MultT θ MA ∅ 1, ∃ F' ∈ MultT θ MB ∅ 1, ∀ (p : P) (v : SmT MA) (h : GA D B),
    IntegrableOn (fun g => K p h g * F v g) 𝓕 ν ∧ ∫ g in 𝓕, K p h g * F v g ∂ν = F' (It p v) h
def PairLifts (D : D7) (X : ProvA) : Prop :=
  ∀ (S S' : D.what₂.Tau → SPar) (aS aT : D.what₂.Tau → ℚ), (∀ τ, RulePar X (S τ) (S' τ) (aS τ) (aT τ)) →
    ∀ (V W : HSp D) (M : DSModel V S) (M' : DSModel W S') (θ : InfFam D) (ψ : AddChar (AF D.host.F) ℂ), IsInfFam θ →
    ∀ ω : WRep V W, IsWeilExp ψ V W aS aT ω →
    ∀ (f₀ : WO V W → ℂ) (It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M), IsVacVec ψ θ M M' f₀ →
      IsItW θ M M' ω (ptOf ψ θ M M' f₀) It →
    ∀ (ν : Measure (GA D W)) (𝓕 : Set (GA D W)), ν.IsHaarMeasure → IsFundamentalDomain (GQ W) 𝓕 ν →
    ∀ f, IsVacF ψ θ (Fr.ofModel M) (Fr.ofModel M') f →
      LiftsM θ M' M ν 𝓕 (fun P g h => thetaKO ω g h (ptOf ψ θ M M' f P)) fun P v => It P v
structure IsIntwF {V W : HSp D} {S S' : D.what₂.Tau → SPar} {Z P : Type} (θ : InfFam D)
    (M : DSModel V S) (M' : DSModel W S') (ω : GA D V × GA D W →* Module.End ℂ (Z → ℂ)) (pt : P → (Z → ℂ))
    (It : P → SmT M' →ₗ[ℂ] SmT M) : Prop where
  ne : ∃ φ, It φ ≠ 0
  bdd : ∀ φ w, ∃ c : ℝ, ∀ v : M'.Vec,
    ‖ellT M w (inclT M (It φ (PiTensorProduct.tprod ℂ v)))‖ ≤ c * ∏ τ, ‖(v τ : M'.H τ)‖
  eqK : ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ φ φ', pt φ' = ω (atTau θ V τ g, 1) (pt φ) →
    ∀ v, inclT M (It φ' v) = actT M τ g (inclT M (It φ v))
  eqg : ∀ τ, ∀ Y ∈ lieAt V τ, ∀ φ φ', (∀ z, HasDerivAt (fun t : ℝ => ω (oneP θ V τ Y t, 1) (pt φ) z) (pt φ' z) 0) →
    ∀ v, DerT M τ Y (It φ v) (It φ' v)
  invK : ∀ τ, ∀ h ∈ Formalism.QuantumDeterminants.UH (gramAt D W τ), ∀ φ φ' v v', pt φ' = ω (1, atTau θ W τ h) (pt φ) →
    inclT M' v' = actT M' τ h (inclT M' v) → It φ' v' = It φ v
  invg : ∀ τ, ∀ Y ∈ lieAt W τ, ∀ φ φ' v v', (∀ z, HasDerivAt (fun t : ℝ => ω (1, oneP θ W τ Y t) (pt φ) z) (pt φ' z) 0) →
    DerT M' τ Y v v' → It φ' v + It φ v' = 0
structure ModelTr (σ : ℂ →+* ℂ) (ε : Bool) (θ : InfFam D) {V : HSp D} {S S₁ : D.what₂.Tau → SPar}
    (M₁ : DSModel (sgn ε V) S₁) (M : DSModel V S) (κ : SmT M₁ ≃+ SmT M) : Prop where
  smul : ∀ (c : ℂ) x, κ (c • x) = σ c • κ x
  cart : ∀ τ, cart M₁ τ = sgnM ε (cart M τ)
  act : ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ x y,
    inclT M₁ y = actT M₁ τ g (inclT M₁ x) ↔ inclT M (κ y) = actT M τ g (inclT M (κ x))
  der : ∀ τ, ∀ Y ∈ lieAt V τ, ∀ x y, DerT M₁ τ Y x y ↔ DerT M τ Y (κ x) (κ y)
  ell : ∀ w₁, ∃ w, ∀ x, ellT M₁ w₁ (inclT M₁ x) = σ (ellT M w (inclT M (κ x)))
  vec : ∀ v₁ : M₁.Vec, ∃ v : M.Vec, κ (PiTensorProduct.tprod ℂ v₁) = PiTensorProduct.tprod ℂ v ∧
    ∀ τ, ‖(v τ : M.H τ)‖ = ‖(v₁ τ : M₁.H τ)‖
  mult : ∀ F ∈ MultT θ M ∅ 1, ∃ F₁ ∈ MultT θ M₁ ∅ 1, ∀ x g, F₁ x g = σ (F (κ x) (ofSgn ε V g))
  mult' : ∀ F₁ ∈ MultT θ M₁ ∅ 1, ∃ F ∈ MultT θ M ∅ 1, ∀ x g, F₁ x g = σ (F (κ x) (ofSgn ε V g))
structure SgnLaw (θ : InfFam D) (ε : Bool) (V : HSp D) : Prop where
  rat : ∀ g, g ∈ GQ (sgn ε V) ↔ ofSgn ε V g ∈ GQ V
  fin : ∀ g, g ∈ GfC (sgn ε V) ↔ ofSgn ε V g ∈ GfC V
  inf : ∀ g, g ∈ GinfC (sgn ε V) ↔ ofSgn ε V g ∈ GinfC V
  grp : ∀ τ, Formalism.QuantumDeterminants.UH (gramAt D (sgn ε V) τ) = Formalism.QuantumDeterminants.UH (gramAt D V τ)
  lie : ∀ τ, lieAt (sgn ε V) τ = lieAt V τ
  atTau : ∀ τ g, ofSgn ε V (atTau θ (sgn ε V) τ g) = atTau θ V τ g
  meas : ∀ (ν : Measure (GA D V)) (𝓕 : Set (GA D V)), ν.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 ν →
    ∃ ν₁ : Measure (GA D (sgn ε V)), ν₁.IsHaarMeasure ∧ IsFundamentalDomain (GQ (sgn ε V)) (ofSgn ε V ⁻¹' 𝓕) ν₁ ∧
      ∀ φ : GA D V → ℂ, (IntegrableOn (fun g => φ (ofSgn ε V g)) (ofSgn ε V ⁻¹' 𝓕) ν₁ ↔ IntegrableOn φ 𝓕 ν) ∧
        ∫ g in ofSgn ε V ⁻¹' 𝓕, φ (ofSgn ε V g) ∂ν₁ = ∫ g in 𝓕, φ g ∂ν
def adjO (S T : HSp D) (y : WO T S) : WO S T :=
  HMul.hMul (HMul.hMul (T.gram⁻¹.map (incA D)) ((y : Matrix (Fin S.rank) (Fin T.rank) (AE D)).map (cA D)).transpose)
    (S.gram.map (incA D))
def dag (S T : HSp D) (f : WO S T → ℂ) : WO T S → ℂ := fun y => starRingEnd ℂ (f (adjO S T y))
structure AdjLaw (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) : Prop where
  invol : ∀ x : WO S T, adjO S T (adjO T S x) = x
  add : ∀ y y' : WO T S, adjO S T (y + y') = adjO S T y + adjO S T y'
  cont : Continuous (adjO S T)
  sympl : ∀ y y' : WO T S, symplO S T (adjO S T y) (adjO S T y') = -symplO T S y y'
  act : ∀ (g : GA D S) (h : GA D T) (y : WO T S), adjO S T (actO T S h g y) = actO S T g h (adjO S T y)
  rat : ∀ y : WO T S, adjO S T y ∈ ratL T S ↔ y ∈ ratL S T
  half : ∀ (e : AE D) (y : WO T S), IsHalf e y → IsHalf (cA D e) (adjO S T y)
  Heisenberg₂ : ∀ (y : WO T S) (f : WO S T → ℂ), heisO ψ T S y (dag S T f) = dag S T (heisO ψ S T (adjO S T y) f)
  theta : ∀ f, IsThetaFunO ψ S T f → IsThetaFunO ψ T S (dag S T f)
def frSgn (ε : Bool) {V : HSp D} (A : Fr V) : Fr (sgn ε V) where
  ε τ a := xor ε (A.ε τ a)
  fr := A.fr
  fr_unit := A.fr_unit
  fr_gram τ := by
    cases ε
    · simp only [Bool.false_xor]
      exact A.fr_gram τ
    · have e : gramAt D (neg V) τ = -gramAt D V τ := by ext i j; simp [gramAt, neg_gram]
      have h : Formalism.REAL.Jm (fun a => xor true (A.ε τ a)) = -Formalism.REAL.Jm (A.ε τ) := by
        ext a b
        by_cases hab : a = b
        · subst hab; cases h : A.ε τ a <;> simp [Formalism.REAL.Jm, h]
        · simp [Formalism.REAL.Jm, hab]
      show _ = gramAt D (neg V) τ
      rw [e, h, ← A.fr_gram τ, Matrix.mul_neg, Matrix.neg_mul]
end GlobalTheory.PairLift
end


