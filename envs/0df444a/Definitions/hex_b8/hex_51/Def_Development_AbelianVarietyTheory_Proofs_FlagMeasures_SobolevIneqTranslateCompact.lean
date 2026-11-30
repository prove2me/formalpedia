-- Prove2me | Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIneqTranslateCompact
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIneqTranslateCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T03:50:02.589255+00:00
-- url     : https://prove2.me/theorems/b85158ed-900e-5db1-aacf-b17a02d7b055
-- title:
--   Sobolev Ineq Translate Compact
-- statement:
--   Definitions and structural lemmas for Sobolev Ineq Translate Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevIneqTranslateCompact.lean

import Mathlib
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarCompactLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.SgInf.SobTranslate
section Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Smooth
variable {k r : ℕ}
end GlobalTheory.SgInf.SobTranslate


