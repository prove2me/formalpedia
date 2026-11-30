-- Prove2me | Definitions.hex_32.hex_b8.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSolutions
-- name    : GroundTheory_AutomorphicForms_PartialDifferential_EllipticSolutions
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:33:14.635396+00:00
-- url     : https://prove2.me/theorems/32b82339-a124-4363-ab1c-7979b63b0e25
-- title:
--   Elliptic Solutions
-- statement:
--   Definitions and structural lemmas for Elliptic Solutions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSolutions.lean

import Mathlib
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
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
variable {n : ℕ}
section Integrable
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
def ofIntegrable {h : E → ℂ} (hh : Integrable h) : 𝓢'(E, ℂ) :=
  MeasureTheory.Lp.toTemperedDistribution (hh.toL1 h)
end Integrable
end
end GroundTheory.Automorphic.Sobolev


