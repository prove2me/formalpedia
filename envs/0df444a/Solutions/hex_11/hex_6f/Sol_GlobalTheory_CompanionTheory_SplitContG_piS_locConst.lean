-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitContG.piS_locConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:09:59.779612+00:00
-- url     : https://prove2.me/submissions/8ab87764-495c-45d6-9b7d-b935c1b4606e

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_81.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitSmoothnessHypothesis
import Definitions.hex_ea.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionLocallyConstant
import Theorems.hex_af.hex_f5.Thm_GlobalTheory_CompanionTheory_PureTensor_LCC_mul
import Theorems.hex_1c.hex_ba.Thm_GlobalTheory_CompanionTheory_SplitPi_piS_mul
import Theorems.hex_ab.hex_39.Thm_GlobalTheory_CompanionTheory_SplitRep_Good_mul
import Theorems.hex_eb.hex_4d.Thm_GlobalTheory_CompanionTheory_SplitSmooth_stab_near
import Theorems.hex_5d.hex_af.Thm_GlobalTheory_RootEx_Radical_Uni_mul
import Theorems.hex_ac.hex_f1.Thm_GlobalTheory_RootEx_Supp_Bd_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitContG
namespace GlobalTheory.CompanionTheory.SplitContG
theorem _root_.solution : GL2LocalData.ForES fun F _ _ _ _ _ _ _ χ => ∀ c₁ : Fˣ →* ℂˣ, IsUnit1 c₁ → ∀ Φ ∈ GL2LocalData.SBE (F × F), ∀ g₀ : GL (Fin 2) F,
    ∃ U ∈ nhds g₀, ∀ g ∈ U, GL2LocalData.piS χ c₁ g Φ = GL2LocalData.piS χ c₁ g₀ Φ := by
  intro F _ _ _ _ _ _ _ χ hχ hχ1 c₁ h₁ Φ hΦ g₀
  have hH := GlobalTheory.CompanionTheory.SplitSmooth.stab_near hχ hχ1 h₁.1 hΦ
  have hU : (fun g => g₀⁻¹ * g) ⁻¹' {u : GL (Fin 2) F | GL2LocalData.piS χ c₁ u Φ = Φ} ∈ nhds g₀ := by
    have hc : ContinuousAt (fun g : GL (Fin 2) F => g₀⁻¹ * g) g₀ := (continuous_const.mul continuous_id).continuousAt
    have h1 : {u : GL (Fin 2) F | GL2LocalData.piS χ c₁ u Φ = Φ} ∈ nhds (g₀⁻¹ * g₀) := by
      rw [inv_mul_cancel]
      exact hH
    exact hc h1
  refine ⟨_, hU, fun g hg => ?_⟩
  have hg' : GL2LocalData.piS χ c₁ (g₀⁻¹ * g) Φ = Φ := hg
  have e : g = g₀ * (g₀⁻¹ * g) := by group
  rw [e, GlobalTheory.CompanionTheory.SplitPi.piS_mul hχ hχ1 c₁ hΦ, hg']
end GlobalTheory.CompanionTheory.SplitContG
