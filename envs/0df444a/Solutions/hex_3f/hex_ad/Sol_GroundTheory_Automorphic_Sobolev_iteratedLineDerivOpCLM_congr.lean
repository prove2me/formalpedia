-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.iteratedLineDerivOpCLM_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:45.909016+00:00
-- url     : https://prove2.me/submissions/a97931db-7647-4383-85e5-7e9482a9b6ca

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
theorem _root_.solution {k k' : ℕ} (h : k = k') (w : Fin k' → E) :
    iteratedLineDerivOpCLM ℂ 𝓢'(E, ℂ) (w ∘ Fin.cast h) = iteratedLineDerivOpCLM ℂ 𝓢'(E, ℂ) w := by
  subst h; rfl
end GroundTheory.Automorphic.Sobolev
