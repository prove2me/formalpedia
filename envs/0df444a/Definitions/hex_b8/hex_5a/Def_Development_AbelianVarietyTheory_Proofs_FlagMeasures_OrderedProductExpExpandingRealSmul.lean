-- Prove2me | Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:42:26.153059+00:00
-- url     : https://prove2.me/theorems/b85a9a69-723f-5077-8dff-2a6ddb86c601
-- title:
--   Ordered Product Exp Expanding Real Smul
-- statement:
--   Definitions and structural lemmas for Ordered Product Exp Expanding Real Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
namespace GlobalTheory.ExpChartExpanding
section General
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
end General
section Frob
open scoped Matrix.Norms.Frobenius
end Frob
end GlobalTheory.ExpChartExpanding


