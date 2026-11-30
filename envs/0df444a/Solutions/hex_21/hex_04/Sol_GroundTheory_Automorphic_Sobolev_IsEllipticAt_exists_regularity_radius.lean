-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.IsEllipticAt.exists_regularity_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:46:36.374886+00:00
-- url     : https://prove2.me/submissions/7237891e-a5f3-4d68-89b7-8c040f21430a

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_11.hex_d7.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_exists_data
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_7c.hex_80.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_memSobolev
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_ba.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sub
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_5c.hex_13.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sub
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_2d.hex_58.Thm_GroundTheory_Automorphic_Sobolev_OpBound_memSobolev
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_4e.hex_ee.Thm_GroundTheory_Automorphic_Sobolev_eq_zero_of_add_eq_zero
import Theorems.hex_24.hex_f2.Thm_GroundTheory_Automorphic_Sobolev_exists_add_eq_of_opBound
import Theorems.hex_1b.hex_48.Thm_GroundTheory_Automorphic_Sobolev_exists_small
import Theorems.hex_51.hex_2f.Thm_GroundTheory_Automorphic_Sobolev_opBound_Qop
import Theorems.hex_eb.hex_07.Thm_GroundTheory_Automorphic_Sobolev_opBound_Rop
import Theorems.hex_c1.hex_b8.Thm_GroundTheory_Automorphic_Sobolev_parametrix_comp_frozenOperator
import Theorems.hex_f6.hex_4b.Thm_GroundTheory_Automorphic_Sobolev_prinOp_add_apply_eq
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
theorem _root_.solution {T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} {m : ℕ} {x₀ : E}
    (hT : IsEllipticAt T m x₀) (hm : 1 ≤ m) :
    ∃ δ > 0, ∀ (s : ℝ) (u : 𝓢'(E, ℂ)), MemSobolev s 2 u →
      (∃ ρ < δ, Distribution.IsVanishingOn u (Metric.closedBall x₀ ρ)ᶜ) →
      MemSobolev (s - m + 1) 2 (T u) → MemSobolev (s + 1) 2 u := by
  obtain ⟨n, a, w, N, rfl, hN, hNl, cl, Cu, hcl, hCu, hlow, hup⟩ := hT.exists_data hm
  obtain ⟨δ, hδ, hsmall⟩ := exists_small a w N x₀ hcl hCu hlow hup hm hN 1
  refine ⟨δ, hδ, fun s u hu ⟨ρ, hρ, hvan⟩ hTu ↦ ?_⟩
  obtain ⟨μ, hμ0, hμ1, hK⟩ := hsmall {s, s + 1}
  have hKs := (hK s (by simp)).1
  have hKs1 := (hK (s + 1) (by simp)).1
  set K := Qop a w x₀ μ 1 ∘L locM a w N x₀ hδ

  have hTu' : (prinOp a w + N) u = P0 a w x₀ u + locM a w N x₀ hδ u :=
    prinOp_add_apply_eq a w N x₀ hNl hδ hρ hvan
  have hid : u + K u = Qop a w x₀ μ 1 ((prinOp a w + N) u) + Rop a w x₀ μ 1 u := by
    have h1 := congrArg (fun A : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) ↦ A u) (parametrix_comp_frozenOperator a w x₀ hμ0.le 1)
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at h1
    rw [hTu', map_add, h1]
    simp only [K, ContinuousLinearMap.comp_apply]
    abel
  have hz : MemSobolev (s + 1) 2 (Qop a w x₀ μ 1 ((prinOp a w + N) u) + Rop a w x₀ μ 1 u) := by
    have h1 := (opBound_Qop a w x₀ hcl hCu hlow hup hμ0.le hμ1 1 (s + 1)).memSobolev
      (u := (prinOp a w + N) u) (by convert hTu using 2; ring)
    have h2 := (opBound_Rop a w x₀ hcl hCu hlow hup hμ0 1 s).memSobolev hu
    refine h1.add (h2.mono ?_)
    have : (1 : ℝ) ≤ ((2 * m * 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * m * 1 := by omega
      exact_mod_cast this
    linarith
  obtain ⟨v, hv, hvK⟩ := exists_add_eq_of_opBound hKs1 hz
  have hdiff : (u - v) + K (u - v) = 0 := by
    rw [map_sub, show u - v + (K u - K v) = (u + K u) - (v + K v) by abel, hid, hvK, sub_self]
  have h0 := eq_zero_of_add_eq_zero hKs (hu.sub (hv.mono (by linarith))) hdiff
  rw [sub_eq_zero] at h0
  rw [h0]; exact hv
end IsEllipticAt
end GroundTheory.Automorphic.Sobolev
