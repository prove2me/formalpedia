-- Prove2me | Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T08:10:18.815477+00:00
-- url     : https://prove2.me/theorems/0a11f29a-3fcf-58a9-9de8-a5945e87511d
-- title:
--   Admissible Empty Of Good
-- statement:
--   Definitions and structural lemmas for Admissible Empty Of Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/AdmissibleEmptyOfGood.lean

import Mathlib
import Definitions.hex_96.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_df.hex_eb.Thm_Formalism_IndefR_FWT_embV_spec
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
structure Base (S T : HSp D) where
  hr : T.rank ≤ S.rank

  F : Frame S T

  G : TypeDat D T.rank

  de : Twist D Circle

  w : Weight D S.rank
  mu0 : (AE D)ˣ →* Circle
  eta : (AE D)ˣ →* Circle
def Base.mu (B : Base S T) : (AE D)ˣ →* Circle := B.mu0 * B.de.chi
structure Base.Good (B : Base S T) : Prop where
  even : Even S.rank
  odd : Odd T.rank
  frame : B.F.Good
  de : B.de.Good
  places : PlacesOK B.G.Pg B.de.Q
  wt : B.w.Good
  sig : ∀ τ, (B.w.p τ, B.w.q τ) = T.sig (tauE D τ)
  sigOK : T.SigOK
  eta : GlobalTheory.WeilParts.IsEtaTilde D B.eta
  hecke : IsHeckeChar D B.mu0
  real : ∀ a, B.mu0 (idF D a) = 1
  unram : UnramOutside B.mu0 B.G.Pg
  tame : B.G.IsFor B.mu
  inf : ∀ τ, HasInfExp D B.mu0 τ ((B.w.c τ : ℚ) - ((B.w.p τ : ℚ) - B.w.q τ) / 2 + 1 / 2)
abbrev PairRep (S T : HSp D) : Type := GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)
abbrev finPt (V : HSp D) (h : GA D V) : Bridge.Gf V := (finHom V).rangeRestrict h
def realGL (θ : InfFam D) (V : HSp D) : GA D V →* GLR D V.rank :=
  MonoidHom.pi fun τ => (Formalism.UG.bc (θ τ)).comp (infHom V)
def series (F : Frame S T) (ω : PairRep S T) (f : WO S T → ℂ) (h : GA D S) : PolF D T.rank S.rank →ₗ[ℂ] (GA D T → ℂ) where
  toFun P g := thetaKO ω h g (F.fock f P)
  map_add' P P' := by funext g; simp only [thetaKO, LinearMap.map_add, Pi.add_apply]
  map_smul' c P := by funext g; simp only [thetaKO, LinearMap.map_smul, Pi.smul_apply, RingHom.id_apply]
theorem series_apply (F : Frame S T) (ω : PairRep S T) (f : WO S T → ℂ) (h : GA D S) (P : PolF D T.rank S.rank) (g : GA D T) :
    series F ω f h P g = ω (h, g) (F.fock f P) 0 := rfl
def TrivAt (V : HSp D) (Q : Finset (Pl D.host.E)) (h : GA D V) : Prop :=
  ∀ i j, (idem Q + cA D (idem Q)) * (Formalism.L2.Theta.mt V h - 1) i j = 0
structure IsClassSystem (V : HSp D) (J : Subgroup (Bridge.Gf V)) {I : Type} (h : I → GA D V) : Prop where
  fin : ∀ i, h i ∈ GfC V
  reps : Bridge.IsReps (Bridge.ratF V) J fun i => finPt V (h i)
  stab : ∀ i, Finite (Bridge.stab (Bridge.ratF V) J (finPt V (h i)))
def lawForms {G Γ W : Type} [Group G] [Group Γ] [AddCommGroup W] [Module ℂ W] (ι : Γ →* G) (ρ : Γ →* Module.End ℂ W)
    (J : Subgroup G) (χ : J →* ℂˣ) : Submodule ℂ (G → W) where
  carrier := {F | ∀ (γ : Γ) (h : G) (k : J), F (ι γ * h * k) = (χ k : ℂ) • ρ γ (F h)}
  add_mem' := by
    intro F F' hF hF' γ h k
    simp only [Pi.add_apply, hF γ h k, hF' γ h k, map_add, smul_add]
  zero_mem' := by
    intro γ h k
    simp
  smul_mem' := by
    intro a F hF γ h k
    simp only [Pi.smul_apply, hF γ h k, map_smul]
    rw [smul_comm]
namespace Base
variable (B : Base S T)
def IsWeil (ν : (AE D)ˣ →* Circle) (ω : PairRep S T) : Prop :=
  IsWeilDatumO B.F.ψ S T (B.mu * ν) (B.mu * ν * B.eta⁻¹) ω
open Classical in

def admitted (Q : Finset (Pl D.host.E)) : Prop := PlacesOK B.G.Pg (B.de.Q ∪ Q) ∧ Disjoint B.de.Q Q
def locFn (Q : Finset (Pl D.host.E)) (φ : ∀ PP : ↥Q, Matrix (Fin T.rank) (Fin S.rank) (kP PP.1) → ℂ)
    (y : Reds D T.rank S.rank) : ℂ :=
  (∏ PP ∈ B.de.Q, flat (B.de.resC PP) (y PP)) * ∏ PP : ↥Q, φ PP (y PP.1)
open Classical in

def vecAt (Q : Finset (Pl D.host.E)) (φ : ∀ PP : ↥Q, Matrix (Fin T.rank) (Fin S.rank) (kP PP.1) → ℂ) : WO S T → ℂ :=
  B.F.vec B.G (B.de.Q ∪ Q) (B.locFn Q φ)
def vecBase : WO S T → ℂ := B.vecAt ∅ fun _ _ => 1
def vecFlat (ψ : Twist D Circle) : WO S T → ℂ := B.vecAt ψ.Q fun PP => flat (ψ.resC PP.1)
def vecFam {C : Type} (Q : Finset (Pl D.host.E))
    (Φ : ∀ PP : Pl D.host.E, C → Matrix (Fin T.rank) (Fin S.rank) (kP PP) → ℚ) (a : ↥Q → C) : WO S T → ℂ :=
  B.vecAt Q fun PP y => ((Φ PP.1 (a PP) y : ℚ) : ℂ)
theorem vecAt_empty (φ : ∀ PP : ↥(∅ : Finset (Pl D.host.E)), Matrix (Fin T.rank) (Fin S.rank) (kP PP.1) → ℂ) :
    B.vecAt ∅ φ = B.vecBase :=
  congrArg (B.vecAt ∅) (funext fun PP => absurd PP.2 (Finset.notMem_empty _))
def act : GA D S →* Module.End ℂ (PolF D T.rank S.rank) := (fockGL T.rank B.w B.F.BS).comp (realGL B.F.θ S)
def valSpace : Submodule ℂ (PolF D T.rank S.rank) := harm T.rank B.w B.F.BS
def latAt (h : Bridge.Gf S) : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E) :=
  Formalism.UG.CS.globLat (Formalism.UG.bc (Lev.swapAE D) h.1) B.F.ΛS
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (emb : D.what₂.Tau → (D.host.E →+* K)) (O : Subring ℂ)
def coefLat (h : Bridge.Gf S) : Submodule O (PolF D T.rank S.rank) :=
  harmLat σ emb O T.rank B.w B.F.BS (B.latAt h)
def theta (ω : PairRep S T) (h : GA D S) : PolF D T.rank S.rank →ₗ[ℂ] (GA D T → ℂ) := series B.F ω B.vecBase h
def thetaLat (ω : PairRep S T) {I : Type} (h : I → GA D S) : Submodule O (GA D T → ℂ) :=
  Submodule.span O {s | ∃ i, ∃ P ∈ B.coefLat σ emb O (finPt S (h i)), s = B.theta ω (h i) P}
def gen (ω : PairRep S T) (ψ : Twist D Circle) (h : GA D S) : PolF D T.rank S.rank →ₗ[ℂ] (GA D T → ℂ) :=
  twistBy T ψ.chi ∘ₗ series B.F ω (B.vecFlat ψ) h
def genSet (ω : PairRep S T) (ψ : Twist D Circle) (h : GA D S) (P : PolF D T.rank S.rank) : Set (GA D T → ℂ) :=
  {s | ∃ hQ, SuppAt (idem ψ.Q) S hQ ∧ s = B.gen ω ψ (h * hQ) P}
def thetaPsi (ω : PairRep S T) (ψ : Twist D Circle) : Submodule O (GA D T → ℂ) :=
  Submodule.span O {s | ∃ h ∈ GfC S, TrivAt S ψ.Q h ∧ ∃ P ∈ B.coefLat σ emb O (finPt S h), s ∈ B.genSet ω ψ h P}
section Univ
variable {C : Type} [AddCommGroup C] [Fintype C]
open Classical in

def xi (ω : PairRep S T) (u : UnivTwist D C) (Q : Finset (Pl D.host.E))
    (Φ : ∀ PP : Pl D.host.E, C → Matrix (Fin T.rank) (Fin S.rank) (kP PP) → ℚ) (h : GA D S) (P : PolF D T.rank S.rank)
    (g : GA D T) : AddMonoidAlgebra ℂ (↥Q → C) :=
  AddMonoidAlgebra.single (Multiplicative.toAdd (detChar T (u.delQ Q) g)) 1 *
    ∑ a : ↥Q → C, AddMonoidAlgebra.single a (series B.F ω (B.vecFam Q Φ a) h P g)
def xiCoef (ω : PairRep S T) (u : UnivTwist D C) (Q : Finset (Pl D.host.E))
    (Φ : ∀ PP : Pl D.host.E, C → Matrix (Fin T.rank) (Fin S.rank) (kP PP) → ℚ) (h : GA D S) (P : PolF D T.rank S.rank)
    (a : ↥Q → C) : GA D T → ℂ :=
  fun g => (B.xi ω u Q Φ h P g).coeff a
omit [Fintype C] in

def univFam (u : UnivTwist D C) (β : ∀ PP : Pl D.host.E, DetBases (kP PP) T.rank S.rank) (PP : Pl D.host.E) :
    C → Matrix (Fin T.rank) (Fin S.rank) (kP PP) → ℚ :=
  univCoef (β PP) (u.kap PP)
omit [Fintype C] in

def IsAdmFam (u : UnivTwist D C) (Q : Finset (Pl D.host.E))
    (Φ : ∀ PP : Pl D.host.E, C → Matrix (Fin T.rank) (Fin S.rank) (kP PP) → ℚ) : Prop :=
  ∀ PP ∈ Q, IsAdmissible (u.kap PP) (Φ PP)
end Univ
open Classical in

def levS (ψ : Twist D Circle) : LevDat D.host.E ℂ S.rank :=
  { r := T.rank, hr := B.hr, t := S.rank - T.rank, s := 1, Pg := B.G.Pg, Q := B.de.Q ∪ ψ.Q, P := B.G.P,
    cg := fun _ => B.G.muC, xq := fun PP => B.de.locC PP * ψ.locC PP }
def levJ (ψ : Twist D Circle) : Subgroup (Bridge.Gf S) :=
  (Lev.toAfE S (lev D.sp.cm S.gram B.F.βS (B.levS ψ))).comap (finHom S).range.subtype
def levLam (ψ : Twist D Circle) : B.levJ ψ →* ℂˣ :=
  (Lev.levCharAfE S B.F.βS (B.levS ψ)).comp ((finHom S).range.subtype.subgroupComap _)
def HasLaw (ψ : Twist D Circle) (f : Bridge.Gf S → PolF D T.rank S.rank) : Prop :=
  ∀ (γ : GQ S) (h : Bridge.Gf S) (k : B.levJ ψ),
    f (Bridge.ratF S γ * h * (k : Bridge.Gf S)) = ((B.levLam ψ k : ℂˣ) : ℂ) • B.act (γ : GA D S) (f h)
def formsC (ψ : Twist D Circle) : Submodule ℂ (Bridge.Gf S → PolF D T.rank S.rank) :=
  Submodule.pi Set.univ (fun _ => B.valSpace) ⊓
    lawForms (Bridge.ratF S) (B.act.comp (GQ S).subtype) (B.levJ ψ) (B.levLam ψ)
def mtLat (ψ : Twist D Circle) : Submodule O (Bridge.Gf S → PolF D T.rank S.rank) :=
  (B.formsC ψ).restrictScalars O ⊓ Submodule.pi Set.univ (B.coefLat σ emb O)
def mtSpace (K' : Subfield ℂ) (ψ : Twist D Circle) : Submodule K' (Bridge.Gf S → PolF D T.rank S.rank) :=
  Submodule.span K' (B.mtLat σ emb O ψ : Set (Bridge.Gf S → PolF D T.rank S.rank))
def classSum (ω : PairRep S T) (ψ : Twist D Circle) {I : Type} [Fintype I] (h : I → GA D S) :
    (Bridge.Gf S → PolF D T.rank S.rank) →ₗ[ℂ] (GA D T → ℂ) :=
  ∑ i, ((Nat.card (Bridge.stab (Bridge.ratF S) (B.levJ ψ) (finPt S (h i))) : ℕ) : ℂ)⁻¹ •
    (series B.F ω (B.vecFlat ψ) (h i) ∘ₗ LinearMap.proj (finPt S (h i)))
variable {B σ emb O}
variable (B)
theorem vecFlat_triv : B.vecFlat (Twist.triv Circle ∅) = B.vecBase := B.vecAt_empty _
theorem gen_triv (ω : PairRep S T) (h : GA D S) (P : PolF D T.rank S.rank) :
    B.gen ω (Twist.triv Circle ∅) h P = B.theta ω h P := by
  rw [gen, LinearMap.comp_apply, vecFlat_triv]
  exact twistBy_one _ _
theorem genSet_triv (ω : PairRep S T) (h : GA D S) (P : PolF D T.rank S.rank) :
    B.genSet ω (Twist.triv Circle ∅) h P = {B.theta ω h P} := by
  have key : ∀ hQ : GA D S, SuppAt (idem (Twist.triv (D := D) Circle ∅).Q) S hQ ↔ hQ = 1 := fun hQ => by
    change SuppAt (idem ∅) S hQ ↔ _
    rw [idem_empty]
    constructor
    · intro h1
      refine Subtype.ext (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_)))
      have := h1 i j
      rw [RingHom.map_zero, add_zero, zero_mul] at this
      exact this.symm
    · rintro rfl i j
      rw [show Formalism.L2.Theta.mt S 1 - 1 = 0 from sub_self _, Matrix.zero_apply, mul_zero]
  ext s
  constructor
  · rintro ⟨hQ, h1, rfl⟩
    rw [(key hQ).1 h1, mul_one, gen_triv]
    rfl
  · rintro rfl
    exact ⟨1, (key 1).2 rfl, by rw [mul_one, gen_triv]⟩
end Base
example (D : D7) : IsCoefRing D.what₂.embLL (Links.labLL D) ⊤ :=
  ⟨fun τ => FWT.embV_spec (RingHom.id _) D.what₂.embLL (RingHom.comp_id _) τ, fun _ => trivial⟩
example (B : Base S T) (ω : PairRep S T) (h : GA D S) (P : PolF D T.rank S.rank) :
    B.genSet ω (Twist.triv Circle ∅) h P = {B.theta ω h P} := B.genSet_triv ω h P
example (F : Frame S T) (ω : PairRep S T) (f : WO S T → ℂ) : series F ω f 1 1 1 = f 0 := by
  have : F.fock f 1 = f := by
    rw [Frame.fock, pureTensorO, pureTensorL]
    have := (MvPolynomial.basisMonomials (FVar D T.rank S.rank) ℂ).constr_basis ℂ
      (fun k : FVar D T.rank S.rank →₀ ℕ => opPow (aPlusAll (heisO F.ψ S T) F.θ (fun τ => cplxO 1 (F.sT τ))
        (fun τ => (F.BS τ).val) F.BT) k f) 0
    rw [MvPolynomial.coe_basisMonomials] at this
    exact this.trans (by simp [opPow])
  rw [series_apply, this, show ((1, 1) : GA D S × GA D T) = 1 from rfl, MonoidHom.map_one]
  rfl
end GlobalTheory.ExportSeries
end


