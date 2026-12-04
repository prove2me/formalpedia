-- Prove2me | Definitions.hex_11.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_CtstepglueHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_CtstepglueHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:19:24.106968+00:00
-- url     : https://prove2.me/theorems/11b9d9b5-47c6-5780-ad6f-996b0b0de71f
-- title:
--   Ctstepglue Holds
-- statement:
--   Definitions and structural lemmas for Ctstepglue Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConstantTermSteps/CtstepglueHolds.lean

import Definitions.hex_e5.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_UnipGLMemAdelicBorel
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
open scoped NumberField.AdeleRing
namespace PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.An PositivityTheory.Rg.Rs.ctstepglue
end PositivityTheory.Rg.Rs
end


