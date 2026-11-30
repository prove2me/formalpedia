-- Prove2me | Definitions.hex_df.hex_1b.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticParametrix
-- name    : GroundTheory_AutomorphicForms_PartialDifferential_EllipticParametrix
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:46:00.579217+00:00
-- url     : https://prove2.me/theorems/df1bc6d5-ae39-4bb0-8af2-33cdbe63c6db
-- title:
--   Elliptic Parametrix
-- statement:
--   Definitions and structural lemmas for Elliptic Parametrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticParametrix.lean

import Mathlib
import Definitions.hex_32.hex_b8.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSolutions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
section Helpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
end Helpers
section Comm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
end Comm
section Parametrix
variable {n : ℕ}
end Parametrix
end
end GroundTheory.Automorphic.Sobolev


