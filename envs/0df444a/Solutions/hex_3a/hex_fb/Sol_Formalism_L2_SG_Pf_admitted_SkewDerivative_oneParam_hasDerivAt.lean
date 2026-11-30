-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.SkewDerivative.oneParam_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:10:32.533554+00:00
-- url     : https://prove2.me/submissions/9586a8b4-22cf-43cf-b68c-66725e9e819b

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_60.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_OneParamHasDerivAt
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_cd.hex_83.Thm_Formalism_MainNotions_OnePlaceEstimates_GridOK_exists
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted Formalism.L2.SG.Pf.admitted.SkewDerivative
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
namespace Formalism.L2.SG.Pf.admitted.SkewDerivative
theorem _root_.solution (φ : ℝ → E →L[ℂ] E) (h0 : φ 0 = 1) (hadd : ∀ s t, φ (s + t) = φ s * φ t)
    (hc : Continuous φ) : ∃ A : E →L[ℂ] E, HasDerivAt φ A 0 := by
  set ψ : ℝ → (E →L[ℂ] E) := fun t => ∫ s in (0 : ℝ)..t, φ s with hψdef
  have hψ : ∀ t, HasDerivAt ψ (φ t) t := fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hψ0 : ψ 0 = 0 := intervalIntegral.integral_same
  have key : ∀ t d : ℝ, φ t * ψ d = ψ (t + d) - ψ t := by
    intro t d
    have h1 : φ t * ψ d = ∫ s in (0 : ℝ)..d, φ t * φ s :=
      ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (φ t)).intervalIntegral_comp_comm
        (hc.intervalIntegrable 0 d)).symm
    rw [h1]
    simp_rw [← hadd]
    rw [intervalIntegral.integral_comp_add_left φ t, add_zero, hψdef]
    exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have hs := hasDerivAt_iff_tendsto_slope.mp (hψ 0)
  rw [h0] at hs
  have hev : ∀ᶠ d in nhdsWithin (0 : ℝ) {0}ᶜ, IsUnit (slope ψ 0 d) ∧ d ∈ ({0}ᶜ : Set ℝ) :=
    (hs.eventually_mem (Units.isOpen.mem_nhds isUnit_one)).and self_mem_nhdsWithin
  obtain ⟨δ, hδu, hδ0⟩ := hev.exists
  have hδ0' : δ ≠ 0 := hδ0
  obtain ⟨u, hu⟩ := hδu
  have hψδ : ψ δ = δ • (u : E →L[ℂ] E) := by
    rw [hu, slope_def_module, hψ0, sub_zero, sub_zero, smul_smul, mul_inv_cancel₀ hδ0', one_smul]
  have e : φ = fun t => δ⁻¹ • (ψ (t + δ) - ψ t) * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by
    funext t
    have h2 := key t δ
    rw [hψδ, mul_smul_comm] at h2
    rw [← h2, smul_smul, inv_mul_cancel₀ hδ0', one_smul, mul_assoc, Units.mul_inv, mul_one]
  have hD : HasDerivAt (fun t => ψ (t + δ) - ψ t) (φ (0 + δ) - φ 0) 0 :=
    (HasDerivAt.comp_add_const 0 δ (hψ (0 + δ))).sub (hψ 0)
  rw [e]
  exact ⟨_, (hD.const_smul δ⁻¹).mul_const _⟩
end Formalism.L2.SG.Pf.admitted.SkewDerivative
