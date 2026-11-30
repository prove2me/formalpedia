-- Prove2me | Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:15:42.914009+00:00
-- url     : https://prove2.me/theorems/e095f154-0ebe-4b05-8df0-c0d15be2c742
-- title:
--   Alternating Coefficient Formula
-- statement:
--   Definitions and structural lemmas for Alternating Coefficient Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
namespace GlobalTheory.AltCoeffPow
def dv (k e : ℕ) (v : ℝ) : ℝ := (e.factorial : ℝ)⁻¹ * (e.descFactorial k : ℝ) * v ^ (e - k)
end GlobalTheory.AltCoeffPow


