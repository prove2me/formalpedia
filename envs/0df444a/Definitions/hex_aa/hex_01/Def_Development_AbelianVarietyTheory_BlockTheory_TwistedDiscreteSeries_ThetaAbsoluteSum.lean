-- Prove2me | Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:25:00.307257+00:00
-- url     : https://prove2.me/theorems/aa010d92-3de7-5d37-8c99-188b0dbb9811
-- title:
--   Theta Absolute Sum
-- statement:
--   Definitions and structural lemmas for Theta Absolute Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaAbsoluteSum.lean

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.MixModel GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
variable {D : D7}
abbrev Letter (D : D7) (m n : ℕ) : Type := D.what₂.Tau × Fin m × Fin n × Bool
def Letter.mat {m n : ℕ} (a : Letter D m n) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.single a.2.1 a.2.2.1 (if a.2.2.2 then Complex.I else 1)
section Semi
variable (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (μ : Measure (WO S T)) (𝓕 : Set (WO S T))
def wordOp (w : List (Letter D T.rank S.rank)) (f : WO S T → ℂ) : WO S T → ℂ :=
  w.foldr (fun a φ => dRho (heisO ψ S T) θ a.1 a.mat φ) f
open Classical in

def semiOn (P : D.what₂.Tau → Prop) (d : ℕ) (f : WO S T → ℂ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (d + 1), ∑ w : Fin k → Letter D T.rank S.rank,
    if ∀ i, P (w i).1 then eLpNorm (wordOp ψ θ S T (List.ofFn w) f) 2 (μ.restrict 𝓕) else 0
def semi (d : ℕ) (f : WO S T → ℂ) : ℝ≥0∞ := semiOn ψ θ S T μ 𝓕 (fun _ => True) d f
def HasLevel (U : AddSubgroup (WO S T)) (f : WO S T → ℂ) : Prop :=
  ∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u f = f
def coef (f : WO S T → ℂ) (a : WO S T) : ℂ := ∫ w in 𝓕, heisO ψ S T a f w * starRingEnd ℂ (f w) ∂μ
def IsPureAt (τ : D.what₂.Tau) (f : WO S T → ℂ) : Prop :=
  ∀ a b : WO S T, a.map (finPart D) = 0 → (∀ τ', τ' ≠ τ → compAt θ τ' a = 0) → compAt θ τ b = 0 →
    coef ψ S T μ 𝓕 f (a + b) * coef ψ S T μ 𝓕 f 0 = coef ψ S T μ 𝓕 f a * coef ψ S T μ 𝓕 f b
end Semi
section Sums
variable {S S₀ T T₀ : HSp D} {ρ ρ' : ℕ} (ψ : AddChar (AF D.host.F) ℂ)
def absSum (d : HypDec S S₀ ρ) (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ)) (f : WO S T → ℂ) : ℝ≥0∞ :=
  ∑' x : ratMx D T.rank ρ, ‖d.mixS T ψ μ 𝓕 f x 0‖ₑ
def absSum₂ (d : HypDec S S₀ ρ) (d' : HypDec T T₀ ρ') (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ))
    (μ' : Measure (Mx D ρ' S₀.rank)) (𝓕' : Set (Mx D ρ' S₀.rank)) (f : WO S T → ℂ) : ℝ≥0∞ :=
  ∑' x : ratMx D T.rank ρ, ∑' y : ratMx D S₀.rank ρ', ‖d'.mixT S₀ ψ μ' 𝓕' (d.mixS T ψ μ 𝓕 f x) y 0‖ₑ
def comb {n : ℕ} (u : Fin n → Matrix (Fin T.rank) (Fin S.rank) D.host.E) (l : Fin n → AF D.host.F) : WO S T :=
  ∑ i, algebraMap (AF D.host.F) (AE D) (l i) • (rat (u i) : Mx D T.rank S.rank)
variable (S T) in

def IsLagPair (u u' : Fin (S.rank * T.rank) → Matrix (Fin T.rank) (Fin S.rank) D.host.E) : Prop :=
  ∀ i j, symplO S T (rat (u i)) (rat (u j)) = 0 ∧ symplO S T (rat (u' i)) (rat (u' j)) = 0 ∧
    symplO S T (rat (u i)) (rat (u' j)) = if i = j then 1 else 0
def ratVec (D : D7) (n : ℕ) : AddSubgroup (Fin n → AF D.host.F) :=
  ((algebraMap D.host.F (AF D.host.F)).toAddMonoidHom.compLeft (Fin n)).range
def lagVal {n : ℕ} (u u' : Fin n → Matrix (Fin T.rank) (Fin S.rank) D.host.E) (μ : Measure (Fin n → AF D.host.F))
    (𝓕 : Set (Fin n → AF D.host.F)) (f : WO S T → ℂ) (l : Fin n → AF D.host.F) : ℂ :=
  ∫ a in 𝓕, heisO ψ S T (comb u' a) (heisO ψ S T (comb u l) f) 0 ∂μ
def lagSum {n : ℕ} (u u' : Fin n → Matrix (Fin T.rank) (Fin S.rank) D.host.E) (μ : Measure (Fin n → AF D.host.F))
    (𝓕 : Set (Fin n → AF D.host.F)) (f : WO S T → ℂ) : ℝ≥0∞ :=
  ∑' l : ratVec D n, ‖lagVal ψ u u' μ 𝓕 f l‖ₑ
end Sums
section Lift
variable {S T : HSp D}
variable (T) in

def RapidMeas (G : GA D T → ℂ) : Prop :=
  (∀ γ ∈ GQ T, ∀ h, G (γ * h) = G h) ∧ Measurable G ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ h, ‖G h‖ * quotHeight T h ^ N ≤ C
def weightInt (A : ℕ) (ν : Measure (GA D T)) (𝓖 : Set (GA D T)) (G : GA D T → ℂ) : ℝ≥0∞ :=
  ∫⁻ h in 𝓖, ENNReal.ofReal (quotHeight T h ^ A) * ‖G h‖ₑ ∂ν
def lift (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (ν : Measure (GA D T)) (𝓖 : Set (GA D T))
    (f : WO S T → ℂ) (G : GA D T → ℂ) : GA D S → ℂ :=
  Formalism.IndefR.Lift.liftInt ν 𝓖 (thetaKO om) f G
def dOm (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (θ : InfFam D) (τ : D.what₂.Tau)
    (X : Matrix (Fin S.rank) (Fin S.rank) ℂ) (f : WO S T → ℂ) : WO S T → ℂ :=
  fun w => deriv (fun t : ℝ => om (oneP θ S τ X t, 1) f w) 0
end Lift
section Statements
variable (A d : ℕ) {S T : HSp D} (ψ : AddChar (AF D.host.F) ℂ) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))
  (θ : InfFam D) (μ : Measure (WO S T)) (𝓕 : Set (WO S T))
structure PairBounds : Prop where

  semi_ne_top : ∀ k f, IsThetaFunO ψ S T f → semi ψ θ S T μ 𝓕 k f ≠ ∞

  mix : ∀ (S₀ : HSp D) (ρ : ℕ) (e : HypDec S S₀ ρ) (μ₁ : Measure (Mx D T.rank ρ)) (𝓕₁ : Set (Mx D T.rank ρ)),
    IsCovolOne (ratMx D T.rank ρ) μ₁ 𝓕₁ → ∀ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) →
    ∃ C : ℝ≥0, ∀ f, IsThetaFunO ψ S T f → HasLevel ψ S T U f →
      (∀ g h, absSum ψ e μ₁ 𝓕₁ (om (g, h) f) ≤
        C * semi ψ θ S T μ 𝓕 d f * ENNReal.ofReal ((height S g * height T h) ^ A)) ∧
      ∀ (ν : Measure (GA D T)) (𝓖 : Set (GA D T)), ν.IsHaarMeasure → IsFundamentalDomain (GQ T) 𝓖 ν →
        ∀ G, RapidMeas T G → ∀ g, ∫⁻ h in 𝓖, absSum ψ e μ₁ 𝓕₁ (om (g, h) f) * ‖G h‖ₑ ∂ν ≤
          C * semi ψ θ S T μ 𝓕 d f * ENNReal.ofReal (height S g ^ A) * weightInt A ν 𝓖 G

  mix₂ : ∀ (S₀ T₀ : HSp D) (ρ ρ' : ℕ) (e : HypDec S S₀ ρ) (e' : HypDec T T₀ ρ')
    (μ₁ : Measure (Mx D T.rank ρ)) (𝓕₁ : Set (Mx D T.rank ρ))
    (μ₂ : Measure (Mx D ρ' S₀.rank)) (𝓕₂ : Set (Mx D ρ' S₀.rank)),
    IsCovolOne (ratMx D T.rank ρ) μ₁ 𝓕₁ → IsCovolOne (ratMx D ρ' S₀.rank) μ₂ 𝓕₂ →
    ∀ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) →
    ∃ C : ℝ≥0, ∀ f, IsThetaFunO ψ S T f → HasLevel ψ S T U f → ∀ g h,
      absSum₂ ψ e e' μ₁ 𝓕₁ μ₂ 𝓕₂ (om (g, h) f) ≤
        C * semi ψ θ S T μ 𝓕 d f * ENNReal.ofReal ((height S g * height T h) ^ A)

  weight_ne_top : ∀ (ν : Measure (GA D T)) (𝓖 : Set (GA D T)), ν.IsHaarMeasure → IsFundamentalDomain (GQ T) 𝓖 ν →
    ∀ G, RapidMeas T G → weightInt A ν 𝓖 G ≠ ∞

  lift_le : ∀ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) →
    ∃ C : ℝ≥0, ∀ f, IsThetaFunO ψ S T f → HasLevel ψ S T U f →
      ∀ (ν : Measure (GA D T)) (𝓖 : Set (GA D T)), ν.IsHaarMeasure → IsFundamentalDomain (GQ T) 𝓖 ν →
        ∀ G, RapidMeas T G → ∀ g, IntegrableOn (fun h => thetaKO om g h f * G h) 𝓖 ν ∧
          ‖lift om ν 𝓖 f G g‖ₑ ≤ C * semi ψ θ S T μ 𝓕 d f * ENNReal.ofReal (height S g ^ A) * weightInt A ν 𝓖 G

  dOm_theta : ∀ τ, ∀ X ∈ lieAt S τ, ∀ f, IsThetaFunO ψ S T f →
    (∀ w, HasDerivAt (fun t : ℝ => om (oneP θ S τ X t, 1) f w) (dOm om θ τ X f w) 0) ∧
      IsThetaFunO ψ S T (dOm om θ τ X f) ∧ ∀ U, HasLevel ψ S T U f → HasLevel ψ S T U (dOm om θ τ X f)

  dOm_cont : ∀ τ, ∀ X ∈ lieAt S τ, ∀ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) → ∀ k : ℕ,
    ∃ (k' : ℕ) (C : ℝ≥0), ∀ f, IsThetaFunO ψ S T f → HasLevel ψ S T U f →
      semi ψ θ S T μ 𝓕 k (dOm om θ τ X f) ≤ C * semi ψ θ S T μ 𝓕 k' f

  lift_deriv : ∀ τ, ∀ X ∈ lieAt S τ, ∀ f, IsThetaFunO ψ S T f →
    ∀ (ν : Measure (GA D T)) (𝓖 : Set (GA D T)), ν.IsHaarMeasure → IsFundamentalDomain (GQ T) 𝓖 ν →
      ∀ G, RapidMeas T G → ∀ g,
        HasDerivAt (fun t : ℝ => lift om ν 𝓖 f G (g * oneP θ S τ X t)) (lift om ν 𝓖 (dOm om θ τ X f) G g) 0
def LagBound : Prop :=
  ∀ u u' : Fin (S.rank * T.rank) → Matrix (Fin T.rank) (Fin S.rank) D.host.E, IsLagPair S T u u' →
    ∀ (μ₁ : Measure (Fin (S.rank * T.rank) → AF D.host.F)) (𝓕₁ : Set (Fin (S.rank * T.rank) → AF D.host.F)),
      μ₁.IsAddHaarMeasure → IsAddFundamentalDomain (ratVec D (S.rank * T.rank)) 𝓕₁ μ₁ → μ₁ 𝓕₁ = 1 →
      ∀ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) →
      ∃ C : ℝ≥0, ∀ f, IsThetaFunO ψ S T f → HasLevel ψ S T U f → ∀ g h,
        lagSum ψ u u' μ₁ 𝓕₁ (om (g, h) f) ≤ C * semi ψ θ S T μ 𝓕 d f * ENNReal.ofReal ((height S g * height T h) ^ A)
def TensorBound : Prop :=
  ∀ τ f, IsThetaFunO ψ S T f → IsPureAt ψ θ S T μ 𝓕 τ f →
    semi ψ θ S T μ 𝓕 d f * eLpNorm f 2 (μ.restrict 𝓕) ≤
      2 ^ d * semiOn ψ θ S T μ 𝓕 (fun τ' => τ' = τ) d f * semiOn ψ θ S T μ 𝓕 (fun τ' => τ' ≠ τ) d f
end Statements
def ForPairs (D : D7) (n : ℕ)
    (P : ∀ {S T : HSp D}, AddChar (AF D.host.F) ℂ → (GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) → InfFam D →
      Measure (WO S T) → Set (WO S T) → Prop) : Prop :=
  ∀ S T : HSp D, S.rank * T.rank = n → ∀ (ψ : AddChar (AF D.host.F) ℂ) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ θ : InfFam D, IsInfFam θ → ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)),
      IsCovolOne (ratMx D T.rank S.rank) μ 𝓕 → P ψ om θ μ 𝓕
def ThetaGrowth : Prop :=
  ∀ deg n : ℕ, ∃ A d : ℕ, ∀ D : D7, Module.finrank ℚ D.host.F = deg →
    ForPairs D n fun ψ om θ μ 𝓕 => PairBounds A d ψ om θ μ 𝓕
def ThetaGrowthAt (D : D7) : Prop :=
  ∀ n : ℕ, ∃ A d : ℕ, ForPairs D n fun ψ om θ μ 𝓕 => PairBounds A d ψ om θ μ 𝓕
def ThetaGrowthFull : Prop :=
  ∀ deg n : ℕ, ∃ A d : ℕ, ∀ D : D7, Module.finrank ℚ D.host.F = deg →
    ForPairs D n fun ψ om θ μ 𝓕 =>
      PairBounds A d ψ om θ μ 𝓕 ∧ LagBound A d ψ om θ μ 𝓕 ∧ TensorBound d ψ θ μ 𝓕
section Basic₂
variable {A d : ℕ} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {θ : InfFam D} {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
example (f : WO S T → ℂ) : semi ψ θ S T μ 𝓕 0 f = eLpNorm f 2 (μ.restrict 𝓕) := by
  simp [semi, semiOn, wordOp]
end Basic₂
end GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
end


