-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.integral_mul_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:29.848155+00:00
-- url     : https://prove2.me/submissions/295a45eb-04e6-493a-87a0-87d61dd5e462

import Mathlib
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus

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
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (Ψ γ : G → ℂ) (c : ℂ) (g : G) :
    ∫ y, Ψ (g * y) * (c * γ y) ∂μ = c * ∫ y, Ψ (g * y) * γ y ∂μ := by
  rw [← integral_const_mul]
  congr 1; funext y; ring
end GroundTheory.Automorphic.IsExpLieAlgebra
