-- Prove2me | Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_MatrixExponentialEntries
-- name    : Development_AbelianVarietyTheory_Counterexamples_JetSurvey_MatrixExponentialEntries
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:24:42.599885+00:00
-- url     : https://prove2.me/theorems/695c82fc-c749-5f0f-8f4a-c224eb0c5be1
-- title:
--   Matrix Exponential Entries
-- statement:
--   Definitions and structural lemmas for Matrix Exponential Entries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/MatrixExponentialEntries.lean

import Mathlib
import Definitions.hex_9b.hex_12.Def_Formalism_PeriodIntegrals_CapelliEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace GlobalTheory.Survey.MatrixExponentialEntries
open PI.UpqRep
abbrev M₁ := Matrix (Fin 1) (Fin 1) ℂ
def chi (m : ℤ) (g : M₁) : ℂ →L[ℂ] ℂ := (g 0 0) ^ m • ContinuousLinearMap.id ℂ ℂ
abbrev W₂ := EuclideanSpace ℂ (Fin 2)
end GlobalTheory.Survey.MatrixExponentialEntries


