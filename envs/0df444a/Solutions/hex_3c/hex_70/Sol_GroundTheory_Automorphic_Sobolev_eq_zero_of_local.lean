-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.eq_zero_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:47:59.58071+00:00
-- url     : https://prove2.me/submissions/eb54e33b-0eb5-4062-ae82-c389d4c127fb

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_1f.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_bump_eq_one
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_cd.hex_fb.Thm_GroundTheory_Automorphic_Sobolev_tsupport_bump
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
theorem _root_.solution {Λ : 𝓢(E, ℂ) → ℂ} {K : Set E} (hK : IsCompact K) {V : E → Set E}
    (hV : ∀ x ∈ K, V x ∈ nhds x)
    (hloc : ∀ x ∈ K, ∀ φ : 𝓢(E, ℂ), tsupport φ ⊆ V x → tsupport φ ⊆ K → Λ φ = 0)
    (hadd : ∀ φ β : 𝓢(E, ℂ), tsupport φ ⊆ K →
      Λ φ = Λ (SchwartzMap.smulLeftCLM ℂ (β : E → ℂ) φ) + Λ (φ - SchwartzMap.smulLeftCLM ℂ (β : E → ℂ) φ))
    {φ : 𝓢(E, ℂ)} (hφ : tsupport φ ⊆ K) : Λ φ = 0 := by
  classical

  have hr : ∀ x ∈ K, ∃ r > 0, Metric.closedBall x (2 * r) ⊆ V x := by
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (hV x hx)
    exact ⟨ε / 4, by positivity, fun y hy ↦ hsub (by
      rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]; linarith)⟩
  choose! r hr0 hrV using hr
  obtain ⟨S, hSK, hcover⟩ := hK.elim_nhds_subcover (fun x ↦ Metric.ball x (r x))
    (fun x hx ↦ Metric.ball_mem_nhds x (hr0 x hx))
  have claim : ∀ T : Finset E, (∀ c ∈ T, c ∈ K) → ∀ ψ : 𝓢(E, ℂ), tsupport ψ ⊆ K →
      tsupport ψ ⊆ ⋃ c ∈ T, Metric.ball c (r c) → Λ ψ = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ ψ hψK hψ
      have hψ0 : ψ = 0 := by
        ext x
        by_contra hx
        have := hψ (subset_tsupport _ hx)
        simp at this
      have h0 := hadd 0 0 (by rw [hψ0] at hψK; exact hψK)
      simp only [map_zero, sub_zero] at h0
      rw [hψ0]; linear_combination (-1 : ℂ) * h0
    | insert c T hc ih =>
      intro hTK ψ hψK hψ
      have hcK : c ∈ K := hTK c (Finset.mem_insert_self c T)
      obtain ⟨β, hβ⟩ : ∃ β : 𝓢(E, ℂ), β = bump c (hr0 c hcK) := ⟨_, rfl⟩
      rw [hadd ψ β hψK]
      have h1 : Λ (SchwartzMap.smulLeftCLM ℂ (β : E → ℂ) ψ) = 0 := by
        apply hloc c hcK
        · rw [SchwartzMap.smulLeftCLM_apply β.hasTemperateGrowth]
          exact (tsupport_smul_subset_left (β : E → ℂ) (ψ : E → ℂ)).trans
            (hβ ▸ (tsupport_bump c _).trans (hrV c hcK))
        · rw [SchwartzMap.smulLeftCLM_apply β.hasTemperateGrowth]
          exact (tsupport_smul_subset_right (β : E → ℂ) (ψ : E → ℂ)).trans hψK
      have h2 : Λ (ψ - SchwartzMap.smulLeftCLM ℂ (β : E → ℂ) ψ) = 0 := by
        have hsupp : tsupport (ψ - SchwartzMap.smulLeftCLM ℂ (β : E → ℂ) ψ : E → ℂ) ⊆
            tsupport ψ ∩ (Metric.ball c (r c))ᶜ := by
          have e : (ψ - SchwartzMap.smulLeftCLM ℂ (β : E → ℂ) ψ : E → ℂ) =
              fun x ↦ (1 - β x) * ψ x := by
            ext x
            simp only [Pi.sub_apply, SchwartzMap.smulLeftCLM_apply_apply β.hasTemperateGrowth,
              smul_eq_mul]
            ring
          rw [e]
          refine Set.subset_inter (tsupport_mul_subset_right) ?_
          refine (tsupport_mul_subset_left).trans (closure_minimal ?_
            Metric.isOpen_ball.isClosed_compl)
          intro x hx hxb
          apply hx
          show 1 - β x = 0
          rw [hβ, bump_eq_one c (hr0 c hcK) (Metric.ball_subset_closedBall hxb), sub_self]
        refine ih (fun c' hc' ↦ hTK c' (Finset.mem_insert_of_mem hc')) _
          (hsupp.trans (Set.inter_subset_left.trans hψK)) ?_
        intro x hx
        obtain ⟨hx1, hx2⟩ := hsupp hx
        have := hψ hx1
        simp only [Finset.set_biUnion_insert, Set.mem_union] at this
        rcases this with h | h
        · exact absurd h hx2
        · exact h
      rw [h1, h2, add_zero]
  exact claim S hSK φ hφ (hφ.trans hcover)
end GroundTheory.Automorphic.Sobolev
