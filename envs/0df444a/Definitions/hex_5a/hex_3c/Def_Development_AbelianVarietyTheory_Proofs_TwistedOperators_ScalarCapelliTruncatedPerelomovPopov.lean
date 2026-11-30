-- Prove2me | Definitions.hex_5a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalarCapelliTruncatedPerelomovPopov
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalarCapelliTruncatedPerelomovPopov
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:32:40.477049+00:00
-- url     : https://prove2.me/theorems/5a3c91fd-6239-5092-ba9f-7150de9c2c18
-- title:
--   Scalar Capelli Truncated Perelomov Popov
-- statement:
--   Definitions and structural lemmas for Scalar Capelli Truncated Perelomov Popov, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScalarCapelliTruncatedPerelomovPopov.lean

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Finset Polynomial
namespace GlobalTheory.ScalarNewton
open Matrix
end GlobalTheory.ScalarNewton
namespace GlobalTheory.ScalarNewton
open Matrix
variable (m : ℕ) (χ : Fin (m + 1) → ℂ)
noncomputable def amat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Formalism.REAL.Amat (fun c => χ c + (((m + 1 : ℕ) : ℂ) - 1) / 2)
noncomputable def pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ[X] :=
  (X : ℂ[X]) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).map C + (amat m χ - (m : ℂ) • 1).map C
end GlobalTheory.ScalarNewton
namespace GlobalTheory.ScalarNewton
open Matrix
end GlobalTheory.ScalarNewton
namespace GlobalTheory.ScalarNewton
open Matrix
end GlobalTheory.ScalarNewton


