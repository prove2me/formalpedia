-- Prove2me | solution 1 for GlobalTheory.FockDensity.dense_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:39.520519+00:00
-- url     : https://prove2.me/submissions/d199a50b-8b5c-462a-8de7-80cebaa19892

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_3a.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LowVanishFockOfLowVanish
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_45.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeisenbergSmoothVectorDerivativeCalculus
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_1b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormCreationAnnihilationWordLeNumberOperatorPowStatement
import Definitions.hex_fa.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylNumberOperatorCommutationStatement
import Definitions.hex_89.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowSubCreationVacuumFockBoundStatement
import Definitions.hex_b0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroAtOneOfIteratedDerivsVanishOfGrowthStatement
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumProjectorRangeAnnihilatedStatement
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEuclideanCoordsHermitianCartanInvolutionStatement
import Definitions.hex_74.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationPreservesFockVectorsTwoFramesStatement
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Theorems.hex_47.hex_3f.Thm_GlobalTheory_FockDensity_dense_coord
import Theorems.hex_f3.hex_96.Thm_GlobalTheory_FockDensity_cpt_cplx
import Theorems.hex_a8.hex_4b.Thm_GlobalTheory_FockDensity_cplx_atPl
import Theorems.hex_bf.hex_83.Thm_GlobalTheory_FockDensity_coe_dH_atPl
import Theorems.hex_f6.hex_f3.Thm_GlobalTheory_FockDensity_coe_dH
import Theorems.hex_79.hex_ae.Thm_GlobalTheory_FockDensity_mem_level
import Theorems.hex_95.hex_cf.Thm_GlobalTheory_FockDensity_crea_mem
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_36.hex_2c.Thm_GlobalTheory_ChainFr_Model_isCartanInv_cart
import Theorems.hex_58.hex_cb.Thm_GlobalTheory_FockIndep_pure_one
import Theorems.hex_9c.hex_d6.Thm_GlobalTheory_Ker_FockAlg_pure_one
import Theorems.hex_1b.hex_be.Thm_GlobalTheory_RealWeil_HM_cartan
import Theorems.hex_05.hex_33.Thm_GlobalTheory_RealWeil_HM_herm
import Theorems.hex_ea.hex_90.Thm_GlobalTheory_RealWeil_isHeis_rhoB
import Theorems.hex_ff.hex_6c.Thm_GlobalTheory_RealWeil_rhoB_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDensity
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size GlobalTheory.ChainFr GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D}
variable (h : Chart θ σ) (hψ : IsStdChar D ψ (-1))
include h
namespace GlobalTheory.FockDensity
theorem _root_.solution (A : Fr V) (B : Fr W) {U : AddSubgroup (WO V W)} (hU : IsOpen (U : Set (WO V W)))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : BB ψ V W →L[ℂ] H)
    (hΦ : ∀ w G, ‖Φ (rhoB hψ w G)‖ = ‖Φ G‖) {ι : Type} [Fintype ι] (u : ι → Ix V W → ℂ) (d : ℕ) {f : BB ψ V W}
    (hf : f ∈ (thetaLevel ψ V W U).comap (coeL ψ V W)) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g ∈ (fockSpan ψ θ A B U).comap (coeL ψ V W), g ∈ (thetaLevel ψ V W U).comap (coeL ψ V W) ∧
      wordSum (fun i => dH (rhoV hψ σ V W) (u i)) (fun x => ‖Φ x‖ₑ) d (f - g) < δ := by
  have hc := HM_cartan (Model.isCartanInv_cart A) (Model.isCartanInv_cart B)
  refine dense_coord HM_herm hc.1 hc.2 (isHeis_rhoB h hψ) Φ (fun v => hΦ _)
    (fun u : {u : WO V W // u ∈ U ∧ u.map (infPart D) = 0} => rhoB hψ u.1) (fun u => rhoB_comm h hψ u.2.2) _ _
    (fun G => (mem_level h hψ hU G).trans
      (and_congr_right' ⟨fun a u => a u.1 u.2.1 u.2.2, fun a u h1 h2 => a ⟨u, h1, h2⟩⟩))
    (fun G hG hv => ?_) (fun z G hG hF => ?_) u d hf hδ
  · have hs := ((mem_level h hψ hU G).1 hG).1
    refine Submodule.subset_span ⟨coeL ψ V W G, 1, ⟨hG.1, fun τ y => ?_⟩, hG, (GlobalTheory.FockIndep.pure_one _).symm⟩
    have := congrArg (coeL ψ V W) (hv (atPl τ y))
    rwa [cplx_atPl, map_add, map_smul, coe_dH_atPl h hψ hs, coe_dH_atPl h hψ hs, map_zero] at this
  · have hs := ((mem_level h hψ hU G).1 hG).1
    rw [Submodule.mem_comap, map_sub, map_smul, coe_dH h hψ hs, coe_dH h hψ hs, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine sum_mem fun τ _ => ?_
    rw [cpt_cplx]
    exact crea_mem h hψ A B U τ _ hF
end GlobalTheory.FockDensity
