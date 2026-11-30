-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.IsEllipticAt.exists_local_solution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:13:48.257093+00:00
-- url     : https://prove2.me/submissions/fbc0aee0-6270-45fc-b7d4-cb0d4895f660

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_11.hex_d7.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_exists_data
import Theorems.hex_52.hex_52.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_prinOp_add_sub
import Theorems.hex_25.hex_b7.Thm_GroundTheory_Automorphic_Sobolev_memSobolev_delta
import Theorems.hex_ff.hex_30.Thm_GroundTheory_Automorphic_Sobolev_exists_add_eq_of_opBound_lt
import Theorems.hex_5a.hex_e9.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sub
import Theorems.hex_ca.hex_1c.Thm_GroundTheory_Automorphic_Sobolev_opBound_smulLeft_fourierMultiplier
import Theorems.hex_58.hex_8b.Thm_GroundTheory_Automorphic_Sobolev_exists_bump_small
import Theorems.hex_b3.hex_7e.Thm_GroundTheory_Automorphic_Sobolev_memLp_weight
import Theorems.hex_3c.hex_76.Thm_GroundTheory_Automorphic_Sobolev_memLp_mul_weight
import Theorems.hex_7c.hex_80.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_memSobolev
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_ba.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sub
import Theorems.hex_5c.hex_13.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sub
import Theorems.hex_2d.hex_58.Thm_GroundTheory_Automorphic_Sobolev_OpBound_memSobolev
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_1f.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_bump_eq_one
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_1b.hex_48.Thm_GroundTheory_Automorphic_Sobolev_exists_small
import Theorems.hex_9c.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_frozenOperator_comp_parametrix
import Theorems.hex_f6.hex_2f.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_add
import Theorems.hex_85.hex_e0.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_smulLeftCLM_sub
import Theorems.hex_51.hex_2f.Thm_GroundTheory_Automorphic_Sobolev_opBound_Qop
import Theorems.hex_57.hex_a8.Thm_GroundTheory_Automorphic_Sobolev_rNSymb_bound
import Theorems.hex_ec.hex_0c.Thm_GroundTheory_Automorphic_Sobolev_rNSymb_hasTemperateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
namespace IsEllipticAt
theorem _root_.solution [Nontrivial E] {T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} {m : ℕ}
    {x₀ : E} (hT : IsEllipticAt T m x₀) (hm : 1 ≤ m) {t : ℝ}
    (ht : t < -(Module.finrank ℝ E : ℝ) / 2) :
    ∃ r > 0, ∃ E₀ : 𝓢'(E, ℂ), MemSobolev (t + m) 2 E₀ ∧
      Distribution.IsVanishingOn (T E₀ - TemperedDistribution.delta x₀) (Metric.ball x₀ r) := by
  obtain ⟨n, a, w, N, rfl, hN, hNl, cl, Cu, hcl, hCu, hlow, hup⟩ := hT.exists_data hm
  set k : ℕ := ⌈(Module.finrank ℝ E : ℝ) - 2 * t⌉₊ + 1
  have hk : (Module.finrank ℝ E : ℝ) < 2 * ((2 * m * k : ℕ) : ℝ) + 2 * t := by
    have h1 : (Module.finrank ℝ E : ℝ) - 2 * t < k := by
      have := Nat.le_ceil ((Module.finrank ℝ E : ℝ) - 2 * t)
      simp only [k]; push_cast; linarith
    have h2 : (k : ℝ) ≤ ((2 * m * k : ℕ) : ℝ) := by
      have : k ≤ 2 * m * k := by nlinarith
      exact_mod_cast this
    linarith
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_small a w N x₀ hcl hCu hlow hup hm hN k
  obtain ⟨μ, hμ0, hμ1, hb⟩ := hsmall {t}
  have hK' := (hb t (by simp)).2
  set g := rNSymb (fun i ↦ a i x₀) w μ k
  have hg : g.HasTemperateGrowth := rNSymb_hasTemperateGrowth _ w μ k
  have hA := memLp_weight (E := E) ht
  have hB : MemLp (fun ξ ↦ g ξ * weight (-t) ξ) 2 volume :=
    memLp_mul_weight hg hk (rNSymb_bound _ w hcl hCu hlow hup hμ0 k)
  obtain ⟨r, hr, hrδ, hrsmall⟩ := exists_bump_small x₀
    (C := (eLpNorm (weight t : E → ℂ) 2 volume).toReal *
      (eLpNorm (fun ξ ↦ g ξ * weight (-t) ξ) 2 volume).toReal) (by positivity) hδ₀
  have hχR : OpBound (smulLeftCLM ℂ (bump x₀ hr : E → ℂ) ∘L Rop a w x₀ μ k) t t (1 / 4) :=
    (opBound_smulLeft_fourierMultiplier (bump x₀ hr) hg t hA hB).mono (by rw [mul_assoc]; exact hrsmall)
  have hK'' := hK'.sub hχR (by norm_num) (by norm_num)
  obtain ⟨v, hv, hvK⟩ := exists_add_eq_of_opBound_lt (by norm_num) (by norm_num) hK''
    (memSobolev_delta x₀ ht)
  refine ⟨r, hr, Qop a w x₀ μ k v, ?_, ?_⟩
  · exact (opBound_Qop a w x₀ hcl hCu hlow hup hμ0.le hμ1 k (t + m)).memSobolev
      (by convert hv using 2; ring)
  · have hZ := isVanishingOn_prinOp_add_sub a w N x₀ hδ₀ (Qop a w x₀ μ k v)
    have hP : P0 a w x₀ (Qop a w x₀ μ k v) = v - Rop a w x₀ μ k v := by
      have := congrArg (fun A : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) ↦ A v) (frozenOperator_comp_parametrix a w x₀ hμ0.le k)
      simpa using this
    have hcut : Distribution.IsVanishingOn
        (smulLeftCLM ℂ (bump x₀ hr : E → ℂ) (Rop a w x₀ μ k v) - Rop a w x₀ μ k v)
        (Metric.ball x₀ r) :=
      isVanishingOn_smulLeftCLM_sub (bump x₀ hr).hasTemperateGrowth
        (fun x hx ↦ bump_eq_one x₀ hr (Metric.ball_subset_closedBall hx)) _
    have e : (prinOp a w + N) (Qop a w x₀ μ k v) - TemperedDistribution.delta x₀ =
        ((prinOp a w + N) (Qop a w x₀ μ k v) -
          (P0 a w x₀ (Qop a w x₀ μ k v) + locM a w N x₀ hδ₀ (Qop a w x₀ μ k v))) +
        (smulLeftCLM ℂ (bump x₀ hr : E → ℂ) (Rop a w x₀ μ k v) - Rop a w x₀ μ k v) := by
      rw [← hvK, hP]
      simp only [sub_apply, ContinuousLinearMap.comp_apply]
      abel
    rw [e]
    exact isVanishingOn_add (hZ.mono (Metric.ball_subset_ball hrδ)) hcut
end IsEllipticAt
end GroundTheory.Automorphic.Sobolev
