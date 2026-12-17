-- Prove2me | Definitions.hex_8c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:08:02.14355+00:00
-- url     : https://prove2.me/theorems/8cbcc82a-c4e1-50ce-9d5a-05c3ae70c38b
-- title:
--   Alternating Binomial Sum Eq Polynomial
-- statement:
--   Definitions and structural lemmas for Alternating Binomial Sum Eq Polynomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingBinomialSumEqPolynomial.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalFibPowExplicit
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.LineForm
namespace GlobalTheory.LineForm.PolyId
def tm (n j : ℕ) : MvPolynomial (Fin 2) ℝ := C ((-1) ^ j * ((n - j).choose j : ℝ)) * X 0 ^ (n - 2 * j) * X 1 ^ j
end GlobalTheory.LineForm.PolyId
namespace GlobalTheory.LineForm
end GlobalTheory.LineForm


