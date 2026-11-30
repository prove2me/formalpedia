-- Prove2me | Definitions.hex_e5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMapNablaSqPad
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMapNablaSqPad
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T09:34:45.974836+00:00
-- url     : https://prove2.me/theorems/e5af5749-b6a4-5734-9019-cc40b1240675
-- title:
--   Exists Map Nabla Sq Pad
-- statement:
--   Definitions and structural lemmas for Exists Map Nabla Sq Pad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMapNablaSqPad.lean

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenericDetPowMulHw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching GlobalTheory.GLDuality
open scoped Matrix
noncomputable section
namespace GlobalTheory.GLDuality
def dropCols (r m : ℕ) : MvPolynomial (Fin r × Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r × Fin m) ℂ :=
  aeval fun v => if h : v.2.val < m then X (v.1, ⟨v.2.val, h⟩) else 0
end GlobalTheory.GLDuality


