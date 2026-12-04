-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.integrated_add_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:13:34.201934+00:00
-- url     : https://prove2.me/submissions/d4645c45-881f-4ff6-b089-24b2625d1260

import Mathlib
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Theorems.hex_6a.hex_4e.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integrable_smul_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (π : BanachRep G E)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution {γ₁ γ₂ : G → ℂ} (h₁ : h.IsTestFunction γ₁) (h₂ : h.IsTestFunction γ₂)
    (w : E) : π.integrated μ (fun y => γ₁ y + γ₂ y) w = π.integrated μ γ₁ w + π.integrated μ γ₂ w := by
  unfold BanachRep.integrated
  simp_rw [add_smul]
  exact integral_add (h.integrable_smul_orbit π μ h₁ w) (h.integrable_smul_orbit π μ h₂ w)
end GroundTheory.Automorphic.IsExpLieAlgebra
