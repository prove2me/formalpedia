-- Prove2me | Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T07:36:48.556432+00:00
-- url     : https://prove2.me/theorems/b3ec69f6-0a21-5674-8270-a203d2330662
-- title:
--   Is Bes Pos Of Bessel Tied
-- statement:
--   Definitions and structural lemmas for Is Bes Pos Of Bessel Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsBesPosOfBesselTied.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e7.hex_e5.Thm_Formalism_UG_P_stdform_sig_neg_one
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec
import Theorems.hex_b3.hex_19.Thm_GlobalTheory_DualPairCheck_symplH_add_right
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_db.hex_6b.Thm_GlobalTheory_WeilTieCheck_symplH_add_right
import Theorems.hex_56.hex_aa.Thm_GlobalTheory_WeilTieCompare_kap_symm_apply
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
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc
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
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA idemFin idemInf IsProbPair)
open GlobalTheory.BesselCompare (eMat)
open GlobalTheory.WeilTieCompare (kap kapT IsChange)
open scoped TensorProduct
namespace GlobalTheory.Per
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def IsUnitN (B : HSp D) {ρ : ℕ} (e : Matrix (Fin B.rank) (Fin ρ) D.host.E) (ν : Measure (NFlag B e))
    (𝓝 : Set (NFlag B e)) : Prop :=
  ν.IsHaarMeasure ∧ IsFundamentalDomain (NFlagQ B e) 𝓝 ν ∧ ν 𝓝 = 1
section Bessel
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
def besFun (ψ : AddChar (AF D.host.F) ℂ) (d : BesDat A B ι) (s : GA D A → GA D B) (φ : GA D A → ℂ) (F : GA D B → ℂ)
    (h : GA D A) (n : NFlag B d.e) : ℂ :=
  star (φ h) * F ((n : GA D B) * s h * (d.y : GA D B)) * star (besChar ψ d (n : GA D B))
def besPer (ψ : AddChar (AF D.host.F) ℂ) (d : BesDat A B ι) (μ : Measure (GA D A)) (𝓕 : Set (GA D A))
    (ν : Measure (NFlag B d.e)) (𝓝 : Set (NFlag B d.e)) (s : GA D A → GA D B) (φ : GA D A → ℂ) (F : GA D B → ℂ) : ℂ :=
  ∫ h in 𝓕, ∫ n in 𝓝, besFun ψ d s φ F h n ∂ν ∂μ
def BesConv (ψ : AddChar (AF D.host.F) ℂ) (d : BesDat A B ι) (μ : Measure (GA D A)) (𝓕 : Set (GA D A))
    (ν : Measure (NFlag B d.e)) (𝓝 : Set (NFlag B d.e)) (s : GA D A → GA D B) (φ : GA D A → ℂ) (F : GA D B → ℂ) : Prop :=
  (∀ h, IntegrableOn (besFun ψ d s φ F h) 𝓝 ν) ∧ IntegrableOn (fun h => ∫ n in 𝓝, besFun ψ d s φ F h n ∂ν) 𝓕 μ
end Bessel
structure IsNegLine (L : HSp D) : Prop where
  rank_one : L.rank = 1
  sigOK : L.SigOK
  neg : ∀ τ, L.sig τ = (0, 1)
def lineVec (L : HSp D) : L.V := ∑ i, L.frame i
def lineNorm (L : HSp D) : D.host.E := L.hD (lineVec L) (lineVec L)
def tPt (L A : HSp D) (c : D.host.E) (a : Fin A.rank → AE D) : WA L A := Matrix.of fun _ k => -(incA D c * a k)
def cenCo (L : HSp D) (c : D.host.E) (t : AE D) : AF D.host.F :=
  algebraMap D.host.F (AF D.host.F) (1 / 2) *
    Algebra.trace (AF D.host.F) (AE D) (incA D (D.host.xi0 * (c * star c) * lineNorm L) * t)
def jacOp (ψ : AddChar (AF D.host.F) ℂ) (L A : HSp D) (c : D.host.E) (a : Fin A.rank → AE D) (t : AE D)
    (f : WA L A → ℂ) : WA L A → ℂ :=
  fun w => ψ (cenCo L c t) * Heisenberg₂ ψ L A (tPt L A c a) f w
structure FJDat (L A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) where
  line : IsNegLine L
  isom : HSpace.IsIsomEmb A B ι

  ρ : ℕ
  codim : A.rank + 2 * ρ = B.rank

  e : Fin ρ → B.V

  f : Fin ρ → B.V
  ee : ∀ i j, B.hD (e i) (e j) = 0
  ff : ∀ i j, B.hD (f i) (f j) = 0
  ef : ∀ i j, B.hD (e i) (f j) = if i = j then 1 else 0
  eA : ∀ i x, B.hD (e i) (ι x) = 0
  fA : ∀ i x, B.hD (f i) (ι x) = 0

  β : Fin (ρ - 1) → D.host.E
  β_ne : ∀ i, β i ≠ 0

  c : D.host.E
  c_ne : c ≠ 0
namespace FJDat
variable {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (d : FJDat L A B ι)
abbrev eM : Matrix (Fin B.rank) (Fin d.ρ) D.host.E := eMat B d.e
abbrev N : Subgroup (GA D B) := NFlag B d.eM
def fTop : B.V := ∑ i : Fin d.ρ, if i.1 + 1 = d.ρ then d.f i else 0
def aCo (n : GA D B) : Fin A.rank → AE D :=
  (gramInvA A).mulVec fun i => hA B (actV B n d.fTop) (vecA B (ι (A.frame i)))
def tCo (n : GA D B) : AE D := hA B (actV B n d.fTop) (vecA B d.fTop)
def jac (ψ : AddChar (AF D.host.F) ℂ) (n : GA D B) (f : WA L A → ℂ) : WA L A → ℂ :=
  jacOp ψ L A d.c (d.aCo n) (d.tCo n) f
def chr (ψ : AddChar (AF D.host.F) ℂ) (n : GA D B) : ℂ :=
  ψ (Algebra.trace (AF D.host.F) (AE D) (∑ i : Fin (d.ρ - 1), incA D (d.β i) *
    hA B (actV B n (d.e ⟨i.1 + 1, by have := i.2; omega⟩)) (vecA B (d.f ⟨i.1, by have := i.2; omega⟩))))
def theta (ψ : AddChar (AF D.host.F) ℂ) (Om : GA D A → WA L A → ℂ) (n : GA D B) (g : GA D A) : ℂ :=
  d.jac ψ n (Om g) 0
def perFun (ψ : AddChar (AF D.host.F) ℂ) (Om : GA D A → WA L A → ℂ) (s : GA D A → GA D B) (φ : GA D A → ℂ)
    (F : GA D B → ℂ) (g : GA D A) (n : d.N) : ℂ :=
  star (φ g) * F ((n : GA D B) * s g) * d.theta ψ Om n g * star (d.chr ψ n)
def per (ψ : AddChar (AF D.host.F) ℂ) (Om : GA D A → WA L A → ℂ) (μ : Measure (GA D A)) (𝓕 : Set (GA D A))
    (ν : Measure d.N) (𝓝 : Set d.N) (s : GA D A → GA D B) (φ : GA D A → ℂ) (F : GA D B → ℂ) : ℂ :=
  ∫ g in 𝓕, ∫ n in 𝓝, d.perFun ψ Om s φ F g n ∂ν ∂μ
def Conv (ψ : AddChar (AF D.host.F) ℂ) (Om : GA D A → WA L A → ℂ) (μ : Measure (GA D A)) (𝓕 : Set (GA D A))
    (ν : Measure d.N) (𝓝 : Set d.N) (s : GA D A → GA D B) (φ : GA D A → ℂ) (F : GA D B → ℂ) : Prop :=
  (∀ g, IntegrableOn (d.perFun ψ Om s φ F g) 𝓝 ν) ∧ IntegrableOn (fun g => ∫ n in 𝓝, d.perFun ψ Om s φ F g n ∂ν) 𝓕 μ
end FJDat
def coefH (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (m : Measure (WA V W) × Set (WA V W)) (f : WA V W → ℂ)
    (u : WA V W) : ℂ :=
  ∫ w in m.2, Heisenberg₂ ψ V W u f w * star (f w) ∂m.1
def IsPureAt (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (ε : AE D) (f : WA V W → ℂ) : Prop :=
  AllSome (fun m : Measure (WA V W) × Set (WA V W) => IsProbPair V W m.1 m.2) fun m =>
    ∀ x y : WA V W, ε • x = x → ε • y = 0 →
      coefH ψ V W m f (x + y) * coefH ψ V W m f 0 = coefH ψ V W m f x * coefH ψ V W m f y
def IsVacAE (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (f : WA V W → ℂ) : Prop :=
  ∃ S : Finset (HeightOneSpectrum (𝓞 D.host.F)), ∀ u ∈ latVWS V W S, Heisenberg₂ ψ V W u f = f
structure IsFact (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (f : WA V W → ℂ) : Prop where
  fin : ∀ v : HeightOneSpectrum (𝓞 D.host.F), IsPureAt ψ V W (idemFin D v) f
  inf : ∀ v : InfinitePlace D.host.F, IsPureAt ψ V W (idemInf D v) f
  vac : IsVacAE ψ V W f
section Comparison₂
variable {X : ThetaX D} {T : ThetaTied D X}
def factSet (Wl : WeilTied D X T) (V W : HSp D) : Set (X.Sch V W) := {Φ | IsFact Wl.ψ V W (Wl.evS V W Φ)}
def omZ (Wl : WeilTied D X T) (L A : HSp D) (Φ : X.Sch L A) (g : GA D A) : WA L A → ℂ :=
  Wl.evS L A (Wl.om L A X.etaT⁻¹ (X.etaT ^ A.rank) (1, g) Φ)
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
def IsBesPos (Wl : WeilTied D X T) (d : BesDat A B ι) (p : X.Pos A B ι) : Prop :=
  ∀ μ 𝓕, IsVolPair D A μ 𝓕 → ∀ ν 𝓝, IsUnitN B d.e ν 𝓝 → ∀ s : GA D A → GA D B, (∀ h, EmbRel B A ι (s h) h) →
    ∀ (σ : X.FJd A B ι) (φ : X.AF A) (F : X.cusp B), IsAniso A ∨ φ ∈ X.cusp A →
      X.Bper A B ι p σ φ F = (T.petC A : ℂ) * besPer Wl.ψ d μ 𝓕 ν 𝓝 s (T.ev A φ) (T.ev B (F : X.AF B))
def IsFJPos (Wl : WeilTied D X T) {L : HSp D} (k : X.FJd A B ι ≃ₗ[ℂ] X.Sch L A) (d : FJDat L A B ι)
    (p : X.Pos A B ι) : Prop :=
  ∀ μ 𝓕, IsVolPair D A μ 𝓕 → ∀ ν 𝓝, IsUnitN B d.eM ν 𝓝 → ∀ s : GA D A → GA D B, (∀ h, EmbRel B A ι (s h) h) →
    ∀ (σ : X.FJd A B ι) (φ : X.AF A) (F : X.cusp B), IsAniso A ∨ φ ∈ X.cusp A →
      X.Bper A B ι p σ φ F =
        (T.petC A : ℂ) * d.per Wl.ψ (omZ Wl L A (k σ)) μ 𝓕 ν 𝓝 s (T.ev A φ) (T.ev B (F : X.AF B))
def trCusp (X : ThetaX D) (B : HSp D) (y : X.Gf B) (F : X.cusp B) : X.cusp B := ⟨X.actF B y F, X.actF_cusp B y F F.2⟩
def IsTranslSum (X : ThetaX D) (p p₀ : X.Pos A B ι) : Prop :=
  ∀ (σ : X.FJd A B ι) (F : X.cusp B), ∃ (n : ℕ) (a : Fin n → ℂ) (σ' : Fin n → X.FJd A B ι) (y : Fin n → X.Gf B),
    ∀ φ, X.Bper A B ι p σ φ F = ∑ i, a i * X.Bper A B ι p₀ (σ' i) φ (trCusp X B (y i) F)
end Comparison₂
def FJInt (D : D7) : Prop :=
  ∀ (X : ThetaX D) (T : ThetaTied D X) (Wl : WeilTied D X T) (L A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (d : FJDat L A B ι),
    1 < A.rank → IsAniso A → ∀ μ 𝓕, μ.IsHaarMeasure → IsFundamentalDomain (GQ A) 𝓕 μ → ∀ ν 𝓝, IsUnitN B d.eM ν 𝓝 →
    ∀ s : GA D A → GA D B, (∀ h, EmbRel B A ι (s h) h) → ∀ (Φ : X.Sch L A) φ F, IsAutFun A φ → IsAutFun B F →
      d.Conv Wl.ψ (omZ Wl L A Φ) μ 𝓕 ν 𝓝 s φ F
def FactPure (D : D7) : Prop :=
  ∀ ψ, IsStdChar D ψ (-1) → ∀ (V W : HSp D) (f : WA V W → ℂ), IsThetaFun ψ V W f →
    (IsFact ψ V W f ↔ GlobalTheory.Mem.Th.IsPureFun ψ V W f)
structure FJTied {X : ThetaX D} {T : ThetaTied D X} (Wl : WeilTied D X T) where

  line : HSp D
  line_neg : IsNegLine line

  eFJ : ∀ t j, j < D.R.m → Odd j → X.FJd (X.Xs t j) (X.Ys t j) (X.iXYs t j) ≃ₗ[ℂ] X.Sch line (X.Xs t j)

  fj : ∀ t j (hj : j < D.R.m) (ho : Odd j) (d : FJDat line (X.Xs t j) (X.Ys t j) (X.iXYs t j)),
    ∃ p, IsFJPos Wl (eFJ t j hj ho) d p

  fj_only : ∀ t j (hj : j < D.R.m) (ho : Odd j) (p : X.Pos (X.Xs t j) (X.Ys t j) (X.iXYs t j)),
    ∃ d : FJDat line (X.Xs t j) (X.Ys t j) (X.iXYs t j), IsFJPos Wl (eFJ t j hj ho) d p
structure PerTied {X : ThetaX D} {T : ThetaTied D X} (Wl : WeilTied D X T) extends FJTied Wl where

  bes : ∀ t j, j < D.R.m → Even j → ∀ d : BesDat (X.Xs t j) (X.Ys t j) (X.iXYs t j),
    (d.y : GA D (X.Ys t j)) = 1 → ∃ p, IsBesPos Wl d p

  bes_all : ∀ t j, j < D.R.m → Even j → ∀ p : X.Pos (X.Xs t j) (X.Ys t j) (X.iXYs t j),
    ∃ d : BesDat (X.Xs t j) (X.Ys t j) (X.iXYs t j), (d.y : GA D (X.Ys t j)) = 1 ∧
      ∃ p₀, IsBesPos Wl d p₀ ∧ IsTranslSum X p p₀

  fact : ∀ V W : HSp D, V.rank ≠ W.rank → X.fact V W = factSet Wl V W
theorem kap_symm_tPt (L A : HSp D) (c : D.host.E) (a : Fin A.rank → AE D) (i : Fin L.rank) (k : Fin A.rank) :
    (kap L A).symm (tPt L A c a) i k = incA D (-(c * L.hD (L.frame i) (lineVec L))) * a k := by
  have : L.hD (L.frame i) (lineVec L) = ∑ m, L.gram m i := by
    simp only [HSpace.hD, lineVec, map_sum, LinearMap.sum_apply, HSpace.gram]
  rw [this, WeilTieCompare.kap_symm_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gramA, Matrix.map_apply, tPt, Matrix.of_apply, map_neg, map_mul,
    map_sum, Finset.mul_sum, neg_mul, Finset.sum_mul, mul_neg, Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring
theorem lineNorm_eq (L : HSp D) : lineNorm L = ∑ i, ∑ k, L.gram k i := by
  simp only [lineNorm, HSpace.hD, lineVec, map_sum, LinearMap.sum_apply, HSpace.gram]
theorem tPt_zero (L A : HSp D) (c : D.host.E) : tPt L A c 0 = 0 := by
  ext i k; simp [tPt]
theorem cenCo_zero (L : HSp D) (c : D.host.E) : cenCo L c 0 = 0 := by
  simp only [cenCo, mul_zero, map_zero]
theorem heis_zero (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (f : WA V W → ℂ) : Heisenberg₂ ψ V W 0 f = f := by
  funext w
  have := DualPairCheck.symplH_add_right V W w 0 0
  rw [add_zero] at this
  simp only [Heisenberg₂, left_eq_add.mp this, add_zero, AddChar.map_zero_eq_one, one_mul]
theorem jacOp_centre (ψ : AddChar (AF D.host.F) ℂ) (L A : HSp D) (c : D.host.E) (t : AE D) (f : WA L A → ℂ) :
    jacOp ψ L A c 0 t f = ψ (cenCo L c t) • f := by
  funext w
  simp only [jacOp, tPt_zero, heis_zero, Pi.smul_apply, smul_eq_mul]
namespace FJDat
variable {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (d : FJDat L A B ι)
theorem hD_fTop (y : B.V) (h : ∀ i, B.hD (d.f i) y = 0) : B.hD d.fTop y = 0 := by
  unfold HSpace.hD at h ⊢
  rw [fTop, map_sum]
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [h]
theorem jac_of_fix (ψ : AddChar (AF D.host.F) ℂ) (n : GA D B) (hn : actV B n d.fTop = vecA B d.fTop)
    (f : WA L A → ℂ) : d.jac ψ n f = f := by
  have ha : d.aCo n = 0 := by
    unfold aCo
    simp only [hn, BesselCompare.hA_vec, d.hD_fTop _ fun i => d.fA i _, map_zero]
    exact Matrix.mulVec_zero _
  have ht : d.tCo n = 0 := by
    unfold tCo
    rw [hn, BesselCompare.hA_vec, d.hD_fTop _ fun i =>
      BesselCompare.hD_swap_zero (d.hD_fTop _ fun j => d.ff j i), map_zero]
  rw [jac, ha, ht, jacOp_centre, cenCo_zero, AddChar.map_zero_eq_one, one_smul]
end FJDat
section Comparison₂
variable {X : ThetaX D} {T : ThetaTied D X} {Wl : WeilTied D X T}
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem trCusp_one (F : X.cusp B) : trCusp X B 1 F = F := Subtype.ext (by simp [trCusp])
theorem isTranslSum_refl (p : X.Pos A B ι) : IsTranslSum X p p :=
  fun σ F => ⟨1, fun _ => 1, fun _ => σ, fun _ => 1, fun φ => by simp [trCusp_one]⟩
theorem codim_XYs (X : ThetaX D) (t : ℕ) {j : ℕ} (hj : j < D.R.m) :
    (X.Ys t j).rank - (X.Xs t j).rank = D.R.m - 1 - j := by
  have hr : D.R.r = D.R.k + D.R.m - 1 := rfl
  rw [X.Xs_rank t j hj.le, X.Ys_rank t j hj.le, mul_add, mul_one]
  omega
theorem odd_codim_XYs (X : ThetaX D) (t : ℕ) {j : ℕ} (hj : j < D.R.m) (he : Even j) :
    Odd ((X.Ys t j).rank - (X.Xs t j).rank) := by
  have hm := Nat.even_iff.1 D.R.m_even
  rw [codim_XYs X t hj, Nat.odd_iff]
  rw [Nat.even_iff] at he
  omega
theorem isBesPos_iff_besGlob (d : BesDat A B ι) (p : X.Pos A B ι) :
    IsBesPos Wl d p ↔ GlobalTheory.Mem.Th.BesGlob T Wl.ψ d p :=
  ⟨fun h σ μ 𝓕 hv s hs φ F hφ ν 𝓝 h1 h2 h3 => h μ 𝓕 hv ν 𝓝 ⟨h1, h2, h3⟩ s hs σ φ F hφ,
    fun h μ 𝓕 hv ν 𝓝 hN s hs σ φ F hφ => h σ μ 𝓕 hv s hs φ F hφ ν 𝓝 hN.1 hN.2.1 hN.2.2⟩
section Realises
open GlobalTheory.Mem.Th (Realises WeilFun Tow RecFun InfF)
variable {θ : InfF D} {Bt : BesselTied D X T Wl} {Wf : WeilFun D Wl.ψ} {Tw : Tow D} {Rc : RecFun D θ Wl.ψ}
theorem bes_of_realises (h : Realises Bt Wf Tw Rc) (t j : ℕ) (hj : j < D.R.m) (he : Even j)
    (d : BesDat (X.Xs t j) (X.Ys t j) (X.iXYs t j)) (hd : (d.y : GA D (X.Ys t j)) = 1) : ∃ p, IsBesPos Wl d p :=
  (h.besAll _ _ _ (odd_codim_XYs X t hj he) (X.Xs_sig t j hj.le).1 (X.iXYs_isom t j hj) d hd).imp fun p hp =>
    (isBesPos_iff_besGlob d p).2 hp.2
theorem bes_only_of_realises (h : Realises Bt Wf Tw Rc) (t j : ℕ) (hj : j < D.R.m) (he : Even j)
    (p : X.Pos (X.Xs t j) (X.Ys t j) (X.iXYs t j)) :
    (∃ d : BesDat (X.Xs t j) (X.Ys t j) (X.iXYs t j), (d.y : GA D (X.Ys t j)) = 1 ∧ IsBesPos Wl d p) ∨ ∃ u,
      (⟨_, _, _, p⟩ : Σ (A A' : HSp D) (ι : A.V →ₗ[D.host.E] A'.V), X.Pos A A' ι) = ⟨_, _, _, X.pos1 u⟩ :=
  (h.besOnly _ _ _ (odd_codim_XYs X t hj he) (X.Xs_sig t j hj.le).1 (X.iXYs_isom t j hj) p).imp_left fun hp =>
    ⟨_, Bt.dat_y _ _ _ _ p, (isBesPos_iff_besGlob _ p).2 hp⟩
theorem fact_of_realises (h : Realises Bt Wf Tw Rc) (hF : FactPure D) (V W : HSp D) : X.fact V W = factSet Wl V W := by
  ext Φ
  have hΦ : Wl.evS V W Φ ∈ Set.range (Wl.evS V W) := ⟨Φ, rfl⟩
  rw [h.sch] at hΦ
  exact (h.fact V W Φ).trans (hF _ Wl.ψ_std V W _ hΦ).symm
def PerTied.ofRealises (h : Realises Bt Wf Tw Rc) (J : FJTied Wl) (hF : FactPure D)
    (h1 : ∀ u, ∃ d : BesDat (D.sp.X 0) (D.sp.Y 0) (D.sp.iXY 0), (d.y : GA D (D.sp.Y 0)) = 1 ∧
      ∃ p₀, IsBesPos Wl d p₀ ∧ IsTranslSum X (X.pos1 u) p₀) : PerTied Wl where
  toFJTied := J
  bes := bes_of_realises h
  bes_all t j hj he p := by
    rcases bes_only_of_realises h t j hj he p with ⟨d, hd, hp⟩ | ⟨u, hu⟩
    · exact ⟨d, hd, p, hp, isTranslSum_refl p⟩
    · have key : ∀ q : Σ (A A' : HSp D) (ι : A.V →ₗ[D.host.E] A'.V), X.Pos A A' ι, q = ⟨_, _, _, X.pos1 u⟩ →
          ∃ d : BesDat q.1 q.2.1 q.2.2.1, (d.y : GA D q.2.1) = 1 ∧ ∃ p₀, IsBesPos Wl d p₀ ∧ IsTranslSum X q.2.2.2 p₀ := by
        rintro q rfl
        exact h1 u
      exact key _ hu
  fact V W _ := fact_of_realises h hF V W
end Realises
end Comparison₂
def negLine (D : D7) : HSp D := Examples₂.stdSpace Examples₂.star_isIntegral 1 (fun _ => true) 0 1
theorem negLine_gram (D : D7) (i j) : (negLine D).gram i j = -1 :=
  (Examples₂.stdSpace_gram_apply Examples₂.star_isIntegral 1 (fun _ => true) 0 1 i j).trans (if_pos (Subsingleton.elim _ _))
theorem isNegLine_negLine (D : D7) : IsNegLine (negLine D) := by
  refine ⟨rfl, fun τ => ?_, fun _ => rfl⟩
  have : (negLine D).gram.map τ = -(1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    rw [Matrix.map_apply, negLine_gram, map_neg, map_one, Subsingleton.elim (α := Fin 1) i j]
    exact congrArg Neg.neg (Matrix.one_apply_eq (α := ℂ) (n := Fin 1) j).symm
  rw [this]
  exact Formalism.UG.P.stdform_sig_neg_one (n := Fin 1)
example (D : D7) : lineNorm (negLine D) = -1 := by
  rw [lineNorm_eq]
  exact (Fin.sum_univ_one _).trans ((Fin.sum_univ_one _).trans (negLine_gram D _ _))
def sixSpace (D : D7) : HSp D :=
  Examples₂.stdSpace Examples₂.star_isIntegral 6 ![false, false, false, true, false, true] 4 2
def twoToSix (D : D7) : (Fin 2 → D.host.E) →ₗ[D.host.E] (Fin 6 → D.host.E) where
  toFun x := ![x 0, x 1, 0, 0, 0, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
theorem sixSpace_hT (D : D7) (x y : Fin 6 → D.host.E) : (sixSpace D).hT x y =
    star (x 0) * y 0 + star (x 1) * y 1 + star (x 2) * y 2 - star (x 3) * y 3 + star (x 4) * y 4 - star (x 5) * y 5 := by
  refine (Examples₂.diagForm_apply 6 _ x y).trans ?_
  simp [Fin.sum_univ_six, Examples₂.sgn]
  ring
def eSix (D : D7) : Fin 2 → Fin 6 → D.host.E := ![![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]]
def fSix (D : D7) : Fin 2 → Fin 6 → D.host.E := ![![0, 0, 2⁻¹, -2⁻¹, 0, 0], ![0, 0, 0, 0, 2⁻¹, -2⁻¹]]
theorem six_rel (D : D7) (i j : Fin 2) (x : Fin 2 → D.host.E) :
    (sixSpace D).hT (eSix D j) (eSix D i) = 0 ∧ (sixSpace D).hT (fSix D j) (fSix D i) = 0 ∧
    (sixSpace D).hT (fSix D j) (eSix D i) = (if i = j then 1 else 0) ∧
    (sixSpace D).hT (twoToSix D x) (eSix D i) = 0 ∧ (sixSpace D).hT (twoToSix D x) (fSix D i) = 0 := by
  have h2 : star (2⁻¹ : D.host.E) = 2⁻¹ := by rw [star_inv₀, star_ofNat]
  have h3 : (2⁻¹ : D.host.E) + 2⁻¹ = 1 := by norm_num
  simp only [sixSpace_hT]
  fin_cases i <;> fin_cases j <;> simp [eSix, fSix, twoToSix, h2, h3]
theorem six_isom (D : D7) :
    HSpace.IsIsomEmb (Examples₂.posSpace Examples₂.star_isIntegral 2) (sixSpace D) (twoToSix D) := by
  intro (x : Fin 2 → D.host.E) (y : Fin 2 → D.host.E)
  refine (sixSpace_hT D (twoToSix D x) (twoToSix D y)).trans (Eq.trans ?_ (Examples₂.diagForm_apply 2 _ x y).symm)
  simp [twoToSix, Fin.sum_univ_two, Examples₂.sgn]
def sixDat (D : D7) (β c : D.host.E) (hβ : β ≠ 0) (hc : c ≠ 0) :
    FJDat (negLine D) (Examples₂.posSpace Examples₂.star_isIntegral 2) (sixSpace D) (twoToSix D) where
  line := isNegLine_negLine D
  isom := six_isom D
  ρ := 2
  codim := (rfl : 2 + 2 * 2 = 6)
  e := eSix D
  f := fSix D
  ee i j := (six_rel D i j 0).1
  ff i j := (six_rel D i j 0).2.1
  ef i j := (six_rel D i j 0).2.2.1
  eA i x := (six_rel D i i x).2.2.2.1
  fA i x := (six_rel D i i x).2.2.2.2
  β _ := β
  β_ne _ := hβ
  c := c
  c_ne := hc
def topDat {L : HSp D} (hL : IsNegLine L) (A : HSp D) : FJDat L A A LinearMap.id where
  line := hL
  isom _ _ := rfl
  ρ := 0
  codim := rfl
  e := Fin.elim0
  f := Fin.elim0
  ee i := i.elim0
  ff i := i.elim0
  ef i := i.elim0
  eA i := i.elim0
  fA i := i.elim0
  β := Fin.elim0
  β_ne i := i.elim0
  c := -1
  c_ne := neg_ne_zero.2 one_ne_zero
example {L : HSp D} (hL : IsNegLine L) (A : HSp D) (ψ Om s φ F g n) :
    (topDat hL A).perFun ψ Om s φ F g n = star (φ g) * F ((n : GA D A) * s g) * Om g 0 := by
  have h0 : (topDat hL A).fTop = 0 := Finset.sum_of_isEmpty (ι := Fin 0) _
  have hv : vecA A 0 = 0 := by funext i; simp [vecA]
  have h1 : (topDat hL A).chr ψ n = 1 := by
    unfold FJDat.chr
    rw [Finset.sum_eq_zero, map_zero, AddChar.map_zero_eq_one]
    exact fun i _ => Fin.elim0 i
  rw [FJDat.perFun, h1, star_one, mul_one, FJDat.theta,
    (topDat hL A).jac_of_fix ψ n (by rw [h0, actV, hv, Matrix.mulVec_zero])]
example (L A : HSp D) (a : Fin A.rank → AE D) (i k) :
    (kap L A).symm (tPt L A (-1) a) i k = incA D (L.hD (L.frame i) (lineVec L)) * a k := by
  rw [kap_symm_tPt, neg_mul, one_mul, neg_neg]
end GlobalTheory.Per
end


