-- Prove2me | Definitions.hex_ef.hex_c8.Def_Formalism_PeriodIntegrals_GZeroLogBound
-- name    : Formalism_PeriodIntegrals_GZeroLogBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:57:00.762176+00:00
-- url     : https://prove2.me/theorems/efc8418d-9fff-538c-8f6e-704005b83de1
-- title:
--   GZero Log Bound
-- statement:
--   Definitions and structural lemmas for GZero Log Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/GZeroLogBound.lean

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.GZeroLogBound
open Formalism.BasicNotions
def Conclusion0 (D : D7) : Prop :=
  ∀ Y : ℝ, (∀ i, (D.host.g i : ℝ) ≤ 2 * Y) → lam0 D ≤ 2 * (D.R.f : ℝ) * (D.R.r : ℝ) ^ 2 * Real.log (2 * Y)
def Target : Prop := ∀ D : D7, Conclusion0 D
end PI.GZeroLogBound


