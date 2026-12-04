-- Prove2me | Definitions.hex_e0.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_UnrXDifferentiable
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_UnrXDifferentiable
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:25:44.258631+00:00
-- url     : https://prove2.me/theorems/e0a79e00-02f4-5585-9b13-1623eb945be2
-- title:
--   Unr XDifferentiable
-- statement:
--   Definitions and structural lemmas for Unr XDifferentiable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/UnrXDifferentiable.lean

import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_0f.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_ExistsFinsetOfCofinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.Gen.WQ
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Filter PositivityTheory.SiegelWeilFormula.Gen.W
open scoped Topology Classical
def unrX (N M : ℕ) (c : ℂ) (q : ℕ) (z : ℂ) : ℂ :=
  ∏ i : Fin N, (1 - c ^ (M + (i : ℕ)) * (q : ℂ) ^ (-(2 * z + N - (i : ℕ))))
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end PositivityTheory.SiegelWeilFormula.Gen.WQ
end


