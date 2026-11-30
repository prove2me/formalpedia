-- Prove2me | solution 1 for GlobalTheory.PolarU.of_jacMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:27:42.314213+00:00
-- url     : https://prove2.me/submissions/52652c3e-41d7-4d6c-ac87-76bb5c852491

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_f2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasFDerivAtOfCompImmersion
import Definitions.hex_04.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetUnitaryMulMul
import Definitions.hex_53.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobianActionUpperRightBlockExpCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open GlobalTheory GlobalTheory.PolarU
namespace GlobalTheory.PolarU
theorem _root_.solution {m n : Type} [Fintype m] [Fintype n] (U : Matrix m m ℂ) (V : Matrix n n ℂ)
    (Z : m → n → ℂ) : Matrix.of (jacMul U V Z) = U * Matrix.of Z * V := rfl
end GlobalTheory.PolarU
