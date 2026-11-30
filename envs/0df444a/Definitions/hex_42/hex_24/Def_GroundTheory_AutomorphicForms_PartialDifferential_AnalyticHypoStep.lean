-- Prove2me | Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
-- name    : GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:19:10.439942+00:00
-- url     : https://prove2.me/theorems/42241158-8005-4da2-8fac-f33de75f72b4
-- title:
--   Analytic Hypo Step
-- statement:
--   Definitions and structural lemmas for Analytic Hypo Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
def wN (χ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) (q : ℕ) : ℝ :=
  l2n (fun x ↦ χ x ^ q * hsD q u x)
end
end GroundTheory.Automorphic.Sobolev


