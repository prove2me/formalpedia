-- Prove2me | Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
-- name    : GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:47:39.612034+00:00
-- url     : https://prove2.me/theorems/edd0d1d8-aef5-4095-b001-e64a7e1afa53
-- title:
--   Analytic Hypo Calc
-- statement:
--   Definitions and structural lemmas for Analytic Hypo Calc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
def hsVec (k : ℕ) (f : 𝔼 → ℂ) (x : 𝔼) : EuclideanSpace ℂ (Fin k → Fin n) :=
  WithLp.toLp 2 (fun J ↦ pdT J f x)
end
end GroundTheory.Automorphic.Sobolev


