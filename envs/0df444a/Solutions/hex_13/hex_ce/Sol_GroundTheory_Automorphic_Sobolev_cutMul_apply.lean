-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.cutMul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:29:23.898401+00:00
-- url     : https://prove2.me/submissions/e5d455c1-0e82-48e4-83ed-1233bdfdab94

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {Ω : Set E} (hΩ : IsOpen Ω) {a : E → ℂ} (ha : ContDiffOn ℝ ∞ a Ω)
    (χ : 𝓢(E, ℂ)) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω) (x : E) :
    cutMul hΩ ha χ hχc hχΩ x = χ x * a x := rfl
end GroundTheory.Automorphic.Sobolev
