-- Prove2me | Definitions.hex_e5.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_UnipGLMemAdelicBorel
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_UnipGLMemAdelicBorel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T14:59:47.480297+00:00
-- url     : https://prove2.me/theorems/e5c3025e-1c61-5888-923f-3c398bde3ee1
-- title:
--   Unip GLMem Adelic Borel
-- statement:
--   Definitions and structural lemmas for Unip GLMem Adelic Borel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConstantTermSteps/UnipGLMemAdelicBorel.lean

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_45.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_ConjBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology Polynomial
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing Pointwise
namespace PositivityTheory.Rg.Rs.ctstepglue
open PositivityTheory.Rg.Rs.An
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def shift (r : ℕ) (x : Fin n → ℝ) (s : ℝ) : Fin n → ℝ := fun i => x i + if (i : ℕ) < r then s else 0
end PositivityTheory.Rg.Rs.ctstepglue
end


