-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.hasCompactSupport_convDeriv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:21:01.665388+00:00
-- url     : https://prove2.me/submissions/c15e2d57-dca5-47b0-a0a6-d51b0df23958

import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Sobolev Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable {h}
theorem _root_.solution {κ : G → ℂ} (hκc : HasCompactSupport κ) (X : 𝔤) :
    HasCompactSupport (h.convDeriv X κ)  := by
  refine HasCompactSupport.intro hκc ?_
  intro y hy
  have hev : κ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
  unfold IsExpLieAlgebra.convDeriv IsExpLieAlgebra.rightDeriv
  have hcont : Continuous h.expG := by
    letI := h.chartedSpace
    exact h.contMDiff_expG.continuous
  have h1 : Filter.Tendsto (fun Y : 𝔤 => ((y⁻¹ * h.expG Y)⁻¹ : G)) (𝓝 0) (𝓝 y) := by
    have : Continuous (fun Y : 𝔤 => ((y⁻¹ * h.expG Y)⁻¹ : G)) := (continuous_const.mul hcont).inv
    simpa using this.tendsto 0
  have h2 : (fun Y : 𝔤 => κ ((y⁻¹ * h.expG Y)⁻¹)) =ᶠ[𝓝 0] fun _ => 0 := h1.eventually hev
  have h3 := h2.fderiv_eq (𝕜 := ℝ)
  simp only [inv_inv] at h3 ⊢
  rw [h3]
  simp

