-- Prove2me | Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:27:11.789293+00:00
-- url     : https://prove2.me/theorems/0289512a-08eb-5fa1-a769-736f49df5714
-- title:
--   Compatible Theta Restrictions
-- statement:
--   Definitions and structural lemmas for Compatible Theta Restrictions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/CompatibleThetaRestrictions.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_aa.hex_ea.Thm_GlobalTheory_Cusp_wittIndex_plane
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_35.hex_e8.Thm_GlobalTheory_VolHeckeCompare_isWittLower_iff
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
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open Formalism.IndefR.Lift (liftInt)
open GlobalTheory.Cusp (constTerm frameFlag)
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.WittDecompositions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def adel {m n : ℕ} (x : Matrix (Fin m) (Fin n) D.host.E) : Matrix (Fin m) (Fin n) (AE D) := x.map (incA D)
abbrev ct {m n : ℕ} (x : Matrix (Fin m) (Fin n) D.host.E) : Matrix (Fin n) (Fin m) D.host.E :=
  Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) x
def IsWittStep (B B' : HSp D) (t : ℕ) (ι : B'.V →ₗ[D.host.E] B.V) (C : Matrix (Fin B.rank) (Fin t) D.host.E) : Prop :=
  B'.rank + 2 * t = B.rank ∧ HSpace.IsIsomEmb B' B ι ∧ IsIsoSub B C ∧ ct (frameMat B B' ι) * B.gram * C = 0
theorem isWittLower_iff (B B' : HSp D) (t : ℕ) : IsWittLower B B' t ↔ ∃ ι C, IsWittStep B B' t ι C :=
  ⟨fun ⟨h, ι, h1, C, h2, h3⟩ => ⟨ι, C, h, h1, h2, h3⟩, fun ⟨ι, C, h, h1, h2, h3⟩ => ⟨h, ι, h1, C, h2, h3⟩⟩
theorem exists_isWittStep_iff (B : HSp D) (t : ℕ) :
    (∃ B' ι C, IsWittStep B B' t ι C ∧ B'.SigOK) ↔ t ≤ GlobalTheory.Cusp.wittIndex B := by
  rw [← GlobalTheory.Cusp.exists_isWittLower_iff]
  exact ⟨fun ⟨B', ι, C, h, h'⟩ => ⟨B', (isWittLower_iff _ _ _).2 ⟨ι, C, h⟩, h'⟩,
    fun ⟨B', h, h'⟩ => let ⟨ι, C, h⟩ := (isWittLower_iff _ _ _).1 h; ⟨B', ι, C, h, h'⟩⟩
theorem IsWittStep.isIsoFrame {B B' : HSp D} {t : ℕ} {ι : B'.V →ₗ[D.host.E] B.V}
    {C : Matrix (Fin B.rank) (Fin t) D.host.E} (h : IsWittStep B B' t ι C) (ht : 1 ≤ t) : IsIsoFrame B C :=
  ⟨ht, h.2.2.1.1, h.2.2.1.2⟩
def IsLeviElt (B B' : HSp D) {t : ℕ} (ι : B'.V →ₗ[D.host.E] B.V) (C : Matrix (Fin B.rank) (Fin t) D.host.E)
    (a : GL (Fin t) (AE D)) (h' : GA D B') (m : GA D B) : Prop :=
  HMul.hMul (Formalism.L2.Theta.mt B m) (adel C) = HMul.hMul (adel C) a.val ∧
    HMul.hMul (Formalism.L2.Theta.mt B m) (adel (frameMat B B' ι)) =
      HMul.hMul (adel (frameMat B B' ι)) (Formalism.L2.Theta.mt B' h')
def IsAutCharGL (t : ℕ) (μ : GL (Fin t) (AE D) →* Circle) : Prop :=
  Continuous μ ∧ ∀ a : GL (Fin t) D.host.E, μ (Matrix.GeneralLinearGroup.map (incA D) a) = 1
def IsAutCharU (V : HSp D) (ξ : GA D V →* Circle) : Prop := Continuous ξ ∧ ∀ γ ∈ GQ V, ξ γ = 1
def detPow {t : ℕ} (a : GL (Fin t) (AE D)) (n : ℕ) : ℝ :=
  (GlobalTheory.Doubling.absE D.host.F D.host.E (Matrix.GeneralLinearGroup.det a) : ℝ) ^ ((n : ℝ) / 2)
def ratMx (D : D7) (m n : ℕ) : AddSubgroup (Mx D m n) :=
  ((incA D).toAddMonoidHom.mapMatrix (m := Fin m) (n := Fin n)).range
def IsRapidCusp (A : HSp D) (f : GA D A → ℂ) : Prop := GlobalTheory.Grow.RapidDec A f ∧ IsCuspFun A f
def IsQuotMeas (A : HSp D) (ν : Measure (GA D A)) (𝓕 : Set (GA D A)) : Prop :=
  ν.IsHaarMeasure ∧ IsFundamentalDomain (GQ A) 𝓕 ν
abbrev Rep (S T : HSp D) : Type := GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)
def IsWeilRep (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (om : Rep S T) : Prop :=
  ∃ χS χT : (AE D)ˣ →* Circle, IsWeilDatumO ψ S T χS χT om
def HasConstS (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (om : Rep S T) (τ : D.what₂.Tau) (κ : ℝ) :
    Prop :=
  ∀ (sS : Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : Matrix (Fin T.rank) (Fin T.rank) ℂ),
    IsCartanInv (gramAt D S τ) sS → IsCartanInv (gramAt D T τ) sT →
    ∀ f, IsThetaFunO ψ S T f → IsFockVacAt (heisO ψ S T) θ τ (cplxO sS sT) f →
    ∀ X ∈ lieAt S τ, X * sS = sS * X → ∀ g, IsAtTau θ S τ (NormedSpace.exp X) g →
      om (g, 1) f = Complex.exp (-(sT.trace / 2 * (sS * X).trace + (κ : ℂ) * X.trace)) • f
def HasConstT (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (om : Rep S T) (τ : D.what₂.Tau) (κ : ℝ) :
    Prop :=
  ∀ (sS : Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : Matrix (Fin T.rank) (Fin T.rank) ℂ),
    IsCartanInv (gramAt D S τ) sS → IsCartanInv (gramAt D T τ) sT →
    ∀ f, IsThetaFunO ψ S T f → IsFockVacAt (heisO ψ S T) θ τ (cplxO sS sT) f →
    ∀ X ∈ lieAt T τ, X * sT = sT * X → ∀ h, IsAtTau θ T τ (NormedSpace.exp X) h →
      om (1, h) f = Complex.exp (sS.trace / 2 * (sT * X).trace + (κ : ℂ) * X.trace) • f
section Target
variable (ψ : AddChar (AF D.host.F) ℂ) (S T T' : HSp D) {t : ℕ} (ι : T'.V →ₗ[D.host.E] T.V)
  (C : Matrix (Fin T.rank) (Fin t) D.host.E)
def resT (μ : Measure (Mx D t S.rank)) (𝓖 : Set (Mx D t S.rank)) (φ : WO S T → ℂ) : WO S T' → ℂ :=
  fun w' => ∫ y in 𝓖, φ (adel C * (y : Matrix (Fin t) (Fin S.rank) (AE D)) +
    adel (frameMat T T' ι) * (w' : Matrix (Fin T'.rank) (Fin S.rank) (AE D))) ∂μ
def CompatT (om : Rep S T) (om' : Rep S T') : Prop :=
  ∀ μ 𝓖, IsCovolOne (ratMx D t S.rank) μ 𝓖 → ∀ (g : GA D S) φ, IsThetaFunO ψ S T φ →
    resT S T T' ι C μ 𝓖 (om (g, 1) φ) = om' (g, 1) (resT S T T' ι C μ 𝓖 φ)
def liftT {S T : HSp D} (ν : Measure (GA D S)) (𝓕 : Set (GA D S)) (om : Rep S T) (f : GA D S → ℂ) (φ : WO S T → ℂ) :
    GA D T → ℂ :=
  liftInt ν 𝓕 (fun h g φ => thetaKO om g h φ) φ f
def ThetaT {S T : HSp D} (ν : Measure (GA D S)) (𝓕 : Set (GA D S)) (om : Rep S T) (π : Submodule ℂ (GA D S → ℂ)) :
    Submodule ℂ (GA D T → ℂ) :=
  Submodule.span ℂ {F | ∃ f ∈ π, ∃ φ, IsThetaFunO ψ S T φ ∧ F = liftT ν 𝓕 om f φ}
def IsTowerT {S T : HSp D} (om : Rep S T) (r : ℕ) (Y : ℕ → HSp D) (ι : ∀ i, (Y i).V →ₗ[D.host.E] T.V)
    (C : ∀ i, Matrix (Fin T.rank) (Fin i) D.host.E) (omY : ∀ i, Rep S (Y i)) : Prop :=
  ∀ i, 1 ≤ i → i ≤ r → IsWittStep T (Y i) i (ι i) (C i) ∧ IsWeilRep ψ S (Y i) (omY i) ∧
    CompatT ψ S T (Y i) (ι i) (C i) om (omY i)
end Target
def CompatExistsT (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (om : Rep S T) : Prop :=
  (∀ θ : InfFam D, IsInfFam θ → ∀ τ, ∃ κ, HasConstS ψ θ S T om τ κ) ∧
    ∀ (T' : HSp D) (t : ℕ) ι (C : Matrix (Fin T.rank) (Fin t) D.host.E), 1 ≤ t → IsWittStep T T' t ι C →
      ∃ om' : Rep S T', IsWeilRep ψ S T' om' ∧ CompatT ψ S T T' ι C om om' ∧
        ∀ θ : InfFam D, IsInfFam θ → ∀ τ κ, HasConstS ψ θ S T om τ κ ↔ HasConstS ψ θ S T' om' τ κ
def LiftConvT (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (om : Rep S T) : Prop :=
  ∀ ν 𝓕, IsQuotMeas S ν 𝓕 → ∀ f, IsRapidCusp S f → ∀ φ, IsThetaFunO ψ S T φ →
    (∀ h, IntegrableOn (fun g => thetaKO om g h φ * f g) 𝓕 ν) ∧ Continuous (liftT ν 𝓕 om f φ) ∧
      ∀ γ ∈ GQ T, ∀ h, liftT ν 𝓕 om f φ (γ * h) = liftT ν 𝓕 om f φ h
def ConstTermT (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (om : Rep S T) : Prop :=
  ∀ (T' : HSp D) (t : ℕ) ι (C : Matrix (Fin T.rank) (Fin t) D.host.E) (ht : 1 ≤ t) (hs : IsWittStep T T' t ι C)
    (om' : Rep S T'), IsWeilRep ψ S T' om' → CompatT ψ S T T' ι C om om' →
    ∃ (μa : GL (Fin t) (AE D) →* Circle) (ξ : GA D T' →* Circle), IsAutCharGL t μa ∧ IsAutCharU T' ξ ∧
      ∀ μ 𝓖, IsCovolOne (ratMx D t S.rank) μ 𝓖 →
        (∀ φ', IsThetaFunO ψ S T' φ' ↔ ∃ φ, IsThetaFunO ψ S T φ ∧ φ' = resT S T T' ι C μ 𝓖 φ) ∧
        ∀ ν 𝓕, IsQuotMeas S ν 𝓕 → ∀ f, IsRapidCusp S f → ∀ φ, IsThetaFunO ψ S T φ →
          (∀ h, constTerm (frameFlag (hs.isIsoFrame ht)) (liftT ν 𝓕 om f φ) h =
            liftT ν 𝓕 om' f (resT S T T' ι C μ 𝓖 (om (1, h) φ)) 1) ∧
          ∀ a h' m, IsLeviElt T T' ι C a h' m →
            constTerm (frameFlag (hs.isIsoFrame ht)) (liftT ν 𝓕 om f φ) m =
              (μa a : ℂ) * (detPow a S.rank : ℂ) * (ξ h' : ℂ) * liftT ν 𝓕 om' f (resT S T T' ι C μ 𝓖 φ) h'
def CuspIffT (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (om : Rep S T) : Prop :=
  ∀ Y ι C omY, IsTowerT ψ om (GlobalTheory.Cusp.wittIndex T) Y ι C omY →
    ∀ ν 𝓕, IsQuotMeas S ν 𝓕 → ∀ π : Submodule ℂ (GA D S → ℂ), (∀ f ∈ π, IsRapidCusp S f) →
      ((∀ F ∈ ThetaT ψ ν 𝓕 om π, IsCuspFun T F) ↔
        ∀ i, 1 ≤ i → i ≤ GlobalTheory.Cusp.wittIndex T → ThetaT ψ ν 𝓕 (omY i) π = ⊥)
section Source
variable (ψ : AddChar (AF D.host.F) ℂ) (S S' T : HSp D) {t : ℕ} (ι : S'.V →ₗ[D.host.E] S.V)
  (C : Matrix (Fin S.rank) (Fin t) D.host.E)
def resS (μ : Measure (Mx D T.rank t)) (𝓖 : Set (Mx D T.rank t)) (φ : WO S T → ℂ) : WO S' T → ℂ :=
  fun w' => ∫ y in 𝓖, φ ((y : Matrix (Fin T.rank) (Fin t) (AE D)) * adel (ct C * S.gram) +
    (w' : Matrix (Fin T.rank) (Fin S'.rank) (AE D)) * adel (S'.gram⁻¹ * ct (frameMat S S' ι) * S.gram)) ∂μ
def CompatS (om : Rep S T) (om' : Rep S' T) : Prop :=
  ∀ μ 𝓖, IsCovolOne (ratMx D T.rank t) μ 𝓖 → ∀ (h : GA D T) φ, IsThetaFunO ψ S T φ →
    resS S S' T ι C μ 𝓖 (om (1, h) φ) = om' (1, h) (resS S S' T ι C μ 𝓖 φ)
def liftS {S T : HSp D} (ν : Measure (GA D T)) (𝓕 : Set (GA D T)) (om : Rep S T) (f : GA D T → ℂ) (φ : WO S T → ℂ) :
    GA D S → ℂ :=
  liftInt ν 𝓕 (thetaKO om) φ f
def ThetaS {S T : HSp D} (ν : Measure (GA D T)) (𝓕 : Set (GA D T)) (om : Rep S T) (π : Submodule ℂ (GA D T → ℂ)) :
    Submodule ℂ (GA D S → ℂ) :=
  Submodule.span ℂ {F | ∃ f ∈ π, ∃ φ, IsThetaFunO ψ S T φ ∧ F = liftS ν 𝓕 om f φ}
def IsTowerS {S T : HSp D} (om : Rep S T) (r : ℕ) (Y : ℕ → HSp D) (ι : ∀ i, (Y i).V →ₗ[D.host.E] S.V)
    (C : ∀ i, Matrix (Fin S.rank) (Fin i) D.host.E) (omY : ∀ i, Rep (Y i) T) : Prop :=
  ∀ i, 1 ≤ i → i ≤ r → IsWittStep S (Y i) i (ι i) (C i) ∧ IsWeilRep ψ (Y i) T (omY i) ∧
    CompatS ψ S (Y i) T (ι i) (C i) om (omY i)
end Source
def CompatExistsS (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (om : Rep S T) : Prop :=
  (∀ θ : InfFam D, IsInfFam θ → ∀ τ, ∃ κ, HasConstT ψ θ S T om τ κ) ∧
    ∀ (S' : HSp D) (t : ℕ) ι (C : Matrix (Fin S.rank) (Fin t) D.host.E), 1 ≤ t → IsWittStep S S' t ι C →
      ∃ om' : Rep S' T, IsWeilRep ψ S' T om' ∧ CompatS ψ S S' T ι C om om' ∧
        ∀ θ : InfFam D, IsInfFam θ → ∀ τ κ, HasConstT ψ θ S T om τ κ ↔ HasConstT ψ θ S' T om' τ κ
def LiftConvS (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (om : Rep S T) : Prop :=
  ∀ ν 𝓕, IsQuotMeas T ν 𝓕 → ∀ f, IsRapidCusp T f → ∀ φ, IsThetaFunO ψ S T φ →
    (∀ g, IntegrableOn (fun h => thetaKO om g h φ * f h) 𝓕 ν) ∧ Continuous (liftS ν 𝓕 om f φ) ∧
      ∀ γ ∈ GQ S, ∀ g, liftS ν 𝓕 om f φ (γ * g) = liftS ν 𝓕 om f φ g
def ConstTermS (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (om : Rep S T) : Prop :=
  ∀ (S' : HSp D) (t : ℕ) ι (C : Matrix (Fin S.rank) (Fin t) D.host.E) (ht : 1 ≤ t) (hs : IsWittStep S S' t ι C)
    (om' : Rep S' T), IsWeilRep ψ S' T om' → CompatS ψ S S' T ι C om om' →
    ∃ (μa : GL (Fin t) (AE D) →* Circle) (ξ : GA D S' →* Circle), IsAutCharGL t μa ∧ IsAutCharU S' ξ ∧
      ∀ μ 𝓖, IsCovolOne (ratMx D T.rank t) μ 𝓖 →
        (∀ φ', IsThetaFunO ψ S' T φ' ↔ ∃ φ, IsThetaFunO ψ S T φ ∧ φ' = resS S S' T ι C μ 𝓖 φ) ∧
        ∀ ν 𝓕, IsQuotMeas T ν 𝓕 → ∀ f, IsRapidCusp T f → ∀ φ, IsThetaFunO ψ S T φ →
          (∀ g, constTerm (frameFlag (hs.isIsoFrame ht)) (liftS ν 𝓕 om f φ) g =
            liftS ν 𝓕 om' f (resS S S' T ι C μ 𝓖 (om (g, 1) φ)) 1) ∧
          ∀ a g' m, IsLeviElt S S' ι C a g' m →
            constTerm (frameFlag (hs.isIsoFrame ht)) (liftS ν 𝓕 om f φ) m =
              (μa a : ℂ) * (detPow a T.rank : ℂ) * (ξ g' : ℂ) * liftS ν 𝓕 om' f (resS S S' T ι C μ 𝓖 φ) g'
def CuspIffS (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (om : Rep S T) : Prop :=
  ∀ Y ι C omY, IsTowerS ψ om (GlobalTheory.Cusp.wittIndex S) Y ι C omY →
    ∀ ν 𝓕, IsQuotMeas T ν 𝓕 → ∀ π : Submodule ℂ (GA D T → ℂ), (∀ f ∈ π, IsRapidCusp T f) →
      ((∀ F ∈ ThetaS ψ ν 𝓕 om π, IsCuspFun S F) ↔
        ∀ i, 1 ≤ i → i ≤ GlobalTheory.Cusp.wittIndex S → ThetaS ψ ν 𝓕 (omY i) π = ⊥)
def TowerGeneral (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (om : Rep S T), IsWeilRep ψ S T om →
    (CompatExistsT ψ S T om ∧ LiftConvT ψ S T om ∧ ConstTermT ψ S T om ∧ CuspIffT ψ S T om) ∧
      CompatExistsS ψ S T om ∧ LiftConvS ψ S T om ∧ ConstTermS ψ S T om ∧ CuspIffS ψ S T om
def TowerAniso (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (om : Rep S T), IsWeilRep ψ S T om → IsAniso S →
    CompatExistsT ψ S T om ∧
    (∀ (T' : HSp D) (t : ℕ) ι (C : Matrix (Fin T.rank) (Fin t) D.host.E) (ht : 1 ≤ t) (hs : IsWittStep T T' t ι C)
      (om' : Rep S T'), IsWeilRep ψ S T' om' → CompatT ψ S T T' ι C om om' →
      ∀ μ 𝓖, IsCovolOne (ratMx D t S.rank) μ 𝓖 → ∀ φ, IsThetaFunO ψ S T φ →
        IsThetaFunO ψ S T' (resT S T T' ι C μ 𝓖 φ) ∧
        (∀ g h, constTerm (frameFlag (hs.isIsoFrame ht)) (fun x => thetaKO om g x φ) h =
          thetaKO om' g 1 (resT S T T' ι C μ 𝓖 (om (1, h) φ))) ∧
        ∀ ν 𝓕, IsQuotMeas S ν 𝓕 → ∀ f : GA D S → ℂ, Continuous f → (∀ γ ∈ GQ S, ∀ g, f (γ * g) = f g) →
          ∀ h, constTerm (frameFlag (hs.isIsoFrame ht)) (liftT ν 𝓕 om (star f) φ) h =
            liftT ν 𝓕 om' (star f) (resT S T T' ι C μ 𝓖 (om (1, h) φ)) 1) ∧
    ∀ Y ι C omY, IsTowerT ψ om (GlobalTheory.Cusp.wittIndex T) Y ι C omY →
      ∀ ν 𝓕, IsQuotMeas S ν 𝓕 → ∀ f : GA D S → ℂ, Continuous f → (∀ γ ∈ GQ S, ∀ g, f (γ * g) = f g) →
        (∀ i, 1 ≤ i → i ≤ GlobalTheory.Cusp.wittIndex T → ∀ φ', IsThetaFunO ψ S (Y i) φ' →
          liftT ν 𝓕 (omY i) (star f) φ' = 0) →
        ∀ φ, IsThetaFunO ψ S T φ → IsCuspFun T (liftT ν 𝓕 om (star f) φ)
def TowerProperty (D : D7) : Prop := TowerAniso D ∧ TowerGeneral D
example (D : D7) : ∃ B' ι C, IsWittStep (CuspDecay.Model.plane D) B' 1 ι C ∧ B'.rank = 0 := by
  obtain ⟨B', ι, C, h, -⟩ := (exists_isWittStep_iff (CuspDecay.Model.plane D) 1).2 (GlobalTheory.Cusp.wittIndex_plane D).ge
  have h1 : B'.rank + 2 * 1 = 2 := h.1
  exact ⟨B', ι, C, h, by omega⟩
example (B B' : HSp D) {t : ℕ} (ι : B'.V →ₗ[D.host.E] B.V) (C : Matrix (Fin B.rank) (Fin t) D.host.E) :
    IsLeviElt B B' ι C 1 1 1 := by
  simp [IsLeviElt, Formalism.L2.Theta.mt]
end GlobalTheory.IndefiniteRowSideFullHecke.WittDecompositions
end


