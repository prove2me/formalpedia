-- Prove2me | solution 1 for GlobalTheory.StdUnn.Inhab.hypotheses_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:02:35.030981+00:00
-- url     : https://prove2.me/submissions/183170d5-50c8-4c7c-bbd3-5f29a22b0512

import Mathlib
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_aa.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsStandardUnitaryChartDoubledSpace
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_9b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsHeckeCharRestrictionEtaInv
import Definitions.hex_cd.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSiegelParabolicConjDoubledCompactStatement
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryHeightIsSiegelHeightFunctionStatement
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumTransportSchwartzBruhatStandardStatement
import Definitions.hex_aa.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransportedSchrodingerStandardLeviActionStatement
import Definitions.hex_4c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransportedSchrodingerSiegelUnipotentActionStatement
import Definitions.hex_1a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylFormulaStandardUnitaryGroupWeilDatumStatement
import Definitions.hex_71.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunctionStatement
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSchwartzAOfIsSchwartzBruhat
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_34.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGaussIndicator
import Theorems.hex_eb.hex_da.Thm_GlobalTheory_StdUnn_Inhab_exists_gauss_indicator
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_Doubling_exists_isMaj
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_0c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SchwartzBruhatMixedFamilies_MixExpansion_std
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift
import Theorems.hex_99.hex_3e.Thm_GlobalTheory_Mem_ThetaNonzero_exists_isCartanInv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6e.hex_fb.Thm_GlobalTheory_SiegelFormula_Model_data_exist
import Theorems.hex_2d.hex_1c.Thm_GlobalTheory_SmoothAutCheck_gramAt_herm
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_SmoothAutCheck_gramAt_unit
import Theorems.hex_72.hex_f5.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_herm
import Theorems.hex_13.hex_c6.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_unit
import Theorems.hex_d8.hex_f3.Thm_GlobalTheory_StdUnn_chart_exists
import Theorems.hex_07.hex_28.Thm_GlobalTheory_StdUnn_isHeckeChar_resEta_inv
import Theorems.hex_8a.hex_3d.Thm_GlobalTheory_StdUnn_shift_char_realPar
import Theorems.hex_f9.hex_f3.Thm_GlobalTheory_T_exists_siegel_parabolic_conj_doubled_compact
import Theorems.hex_e1.hex_fb.Thm_GlobalTheory_T_exists_weilDatum_transport_schwartzBruhat_standard
import Theorems.hex_53.hex_ab.Thm_GlobalTheory_T_standardUnitaryHeight_isSiegelHeightFunction
import Theorems.hex_1d.hex_21.Thm_GlobalTheory_T_transportedSchrodinger_siegelUnipotentAction
import Theorems.hex_82.hex_ef.Thm_GlobalTheory_T_transportedSchrodinger_standardLeviAction
import Theorems.hex_84.hex_4d.Thm_GlobalTheory_T_weyl_formula_standardUnitaryGroup_weilDatum
import Theorems.hex_d3.hex_a2.Thm_GlobalTheory_weilRepresentationUnitaryPair
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.Inhab
namespace GlobalTheory.StdUnn.Inhab
theorem _root_.solution : ∀ (D : D7) (A B : HSp D), ∃ (ψ : AddChar (AF D.host.F) ℂ) (χ : (AE D)ˣ →* Circle) (θ : InfFam D) (m : Measure (Mx D B.rank A.rank)) (𝓕 : Set (Mx D B.rank A.rank)) (omS : G D A.rank →* Module.End ℂ (schwartzA θ B.rank A.rank)) (H : G D A.rank → ℝ≥0) (l : D.what₂.Tau → ℝ) (s : RealMat B) (Φ : schwartzA θ B.rank A.rank), IsCharAF D.host.F ψ ∧ IsHeckeChar D χ ∧ ResEta D χ B.rank ∧ IsInfFam θ ∧ IsCovolOne (ratMx D B.rank A.rank) m 𝓕 ∧ IsWeilSch ψ χ θ B m omS ∧ IsHeight H ∧ HasRealPar ψ θ l ∧ (∀ τ, IsCartanInv (gramAt D B τ) (s τ)) ∧ Φ.1 ∈ fockA θ B A.rank l s ∧ Φ.1 0 ≠ 0 := by
  intro D A B
  obtain ⟨-, ψ₀, χB, omh, -, ν, 𝓨, -, hω, -, -, hν⟩ :=
    GlobalTheory.SiegelFormula.Model.data_exist GlobalTheory.weilRepresentationUnitaryPair A B
  obtain ⟨θ, hθ⟩ := hω.std.2.1
  obtain ⟨μ, hμ, hp⟩ := GlobalTheory.T.exists_siegel_parabolic_conj_doubled_compact D
  obtain ⟨κ, hκ⟩ := GlobalTheory.StdUnn.chart_exists D A μ hμ
  obtain ⟨a, ha⟩ := exists_isMaj A
  obtain ⟨p, hpc⟩ := hp A a ha κ hκ
  obtain ⟨omS, hT⟩ := GlobalTheory.T.exists_weilDatum_transport_schwartzBruhat_standard D ψ₀ A B χB omh hω ν 𝓨 hν θ hθ κ
  obtain ⟨lam, hlam, hψ, l, hl, hla⟩ := GlobalTheory.StdUnn.shift_char_realPar D ψ₀ hω.std θ hθ μ hμ
  obtain ⟨hχ1, hχ2⟩ := GlobalTheory.StdUnn.isHeckeChar_resEta_inv D χB B.rank hω.hecT hω.resT
  have hc : ∀ τ, ∃ s, IsCartanInv (gramAt D B τ) s := fun τ =>
    GlobalTheory.Mem.ThetaNonzero.exists_isCartanInv (GlobalTheory.SmoothForms.RealPts.gramAt_herm B τ)
      (GlobalTheory.SmoothForms.RealPts.gramAt_unit B τ)
  choose s hs using hc
  have hl0 : ∀ τ, l τ ≠ 0 := fun τ h => by
    have e := hla τ
    rw [h, abs_zero] at e
    have h1 : tauE D τ D.host.xi0 ≠ 0 := (map_ne_zero _).2 (GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D)
    have h2 : tauE D τ μ ≠ 0 := (map_ne_zero _).2 hμ.1
    exact div_ne_zero (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h2) e.symm
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_gauss_indicator D θ A B l hl0 s hs
  refine ⟨shift ψ₀ lam, χB⁻¹, θ, ν, 𝓨, omS, hgtStd A a κ p, l, s, Φ, hψ, hχ1, hχ2, hθ, hν, ⟨?_, ?_, ?_⟩,
    GlobalTheory.T.standardUnitaryHeight_isSiegelHeightFunction D A μ hμ κ hκ a p hpc, hl, hs, hΦ, hΦ0⟩
  · exact GlobalTheory.T.transportedSchrodinger_standardLeviAction D ψ₀ A B χB omh hω ν 𝓨 hν θ hθ μ hμ κ hκ omS hT lam hlam
  · exact GlobalTheory.T.transportedSchrodinger_siegelUnipotentAction D ψ₀ A B χB omh hω ν 𝓨 hν θ hθ μ hμ κ hκ omS hT lam hlam
  · exact GlobalTheory.T.weyl_formula_standardUnitaryGroup_weilDatum D ψ₀ A B χB omh hω ν 𝓨 hν θ hθ μ hμ κ hκ omS hT lam hlam
end GlobalTheory.StdUnn.Inhab
