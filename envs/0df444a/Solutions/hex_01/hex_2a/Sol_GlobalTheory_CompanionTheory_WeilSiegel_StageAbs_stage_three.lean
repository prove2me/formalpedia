-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.StageAbs.stage_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:56:28.191784+00:00
-- url     : https://prove2.me/submissions/b282cc6b-23f3-4be3-a206-6e8c4ab4a345

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_74.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationParameterContinuousStatement
import Definitions.hex_35.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DisintegrationDensityExists
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedDisintegrationComposition
import Theorems.hex_56.hex_dc.Thm_GlobalTheory_CompanionTheory_WeilSiegel_StageAbs_lintegral_ofReal_fibre
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_WittE_IsIsom_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_97.hex_11.Thm_GlobalTheory_T_disintegration_parameter_continuous
import Theorems.hex_de.hex_dc.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_refl
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_f3.hex_3a.Thm_GroundTheory_Automorphic_IsCongr_refl
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
open Set Filter
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (IsFibreFamily)
variable {V₁ D H₁ H₃ A P Y₁ Y₃ : Type}
  [TopologicalSpace V₁] [T2Space V₁] [LocallyCompactSpace V₁] [SecondCountableTopology V₁]
  [MeasurableSpace V₁] [BorelSpace V₁]
  [TopologicalSpace D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
  [MeasurableSpace D] [BorelSpace D]
  [TopologicalSpace H₁] [T2Space H₁] [LocallyCompactSpace H₁] [SecondCountableTopology H₁]
  [MeasurableSpace H₁] [BorelSpace H₁]
  [TopologicalSpace H₃] [T2Space H₃] [LocallyCompactSpace H₃] [SecondCountableTopology H₃]
  [MeasurableSpace H₃] [BorelSpace H₃]
  [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace P] [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P]
namespace GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
theorem _root_.solution {δ : Measure D} {ν₃ : Measure H₃} {f₃ : D → Y₃} {ι₃ : H₃ → Y₃} {q₃ : D → H₃}
    {U₁ : Set V₁} {U₃ : Set D} {m₃ : H₃ → Measure D} (hU₃ : IsOpen U₃) (hq₃ : Continuous q₃)
    (hι₃ : Function.Injective ι₃) (hf₃ : ∀ v, f₃ v = ι₃ (q₃ v))
    (hm₃ : IsFibreFamily δ f₃ ι₃ U₃ ν₃ univ m₃) {ψ : V₁ × A × P × D → ℝ} (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hψt : ∀ p ∈ tsupport ψ, p.1 ∈ U₁ ∧ p.2.2.2 ∈ U₃)
    (hψ0 : ∀ p, 0 ≤ ψ p) :
    ∃ θ : (V₁ × A × P) × H₃ → ℝ, Continuous θ ∧ HasCompactSupport θ ∧
      (∀ z ∈ tsupport θ, z.1.1 ∈ U₁) ∧ (∀ z, 0 ≤ θ z) ∧
      ∀ x a s Z, ∫⁻ Y, ENNReal.ofReal (ψ (x, a, s, Y)) ∂(m₃ Z) =
        ENNReal.ofReal (θ ((x, a, s), Z)) := by
  let e : ((V₁ × A × P) × D) ≃ₜ (V₁ × A × P × D) :=
    (Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr (Homeomorph.prodAssoc _ _ _))
  have hc : Continuous (ψ ∘ e) := hψc.comp e.continuous
  have hs : HasCompactSupport (ψ ∘ e) := hψs.comp_homeomorph e
  have ht : ∀ p ∈ tsupport (ψ ∘ e), e p ∈ tsupport ψ := fun p hp => by
    rwa [tsupport_comp_eq_preimage] at hp
  have hU : ∀ p ∈ tsupport (ψ ∘ e), p.2 ∈ U₃ := fun p hp => (hψt _ (ht p hp)).2
  obtain ⟨c1, c2, c3⟩ := GlobalTheory.T.disintegration_parameter_continuous D H₃ Y₃ (V₁ × A × P) δ ν₃ f₃ ι₃ q₃ U₃ m₃ hU₃ hq₃ hι₃ hf₃ hm₃
    (ψ ∘ e) hc hs hU
  refine ⟨_, c1, c2, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨v, hv, -⟩ := c3 z hz
    exact (hψt _ (ht _ hv)).1
  · intro z
    exact integral_nonneg fun v => hψ0 _
  · intro x a s Z
    exact lintegral_ofReal_fibre hm₃ hc hs hU (fun p => hψ0 _) (x, a, s) Z
end GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
