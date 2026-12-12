-- Prove2me | solution 1 for RleRelaxationV3.product_vector_ceiling_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:55:43.759457+00:00
-- url     : https://prove2.me/submissions/4b4ad819-50b0-4465-92ae-d4582ecd19b2

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution :
    let projNormSq : Q := qMul ⟨1, 2, by decide⟩ ⟨1, 3, by decide⟩
    let basisTrace : Q := qMul (qOfInt 6) projNormSq
    let avgRayleigh : Q := qMul basisTrace ⟨1, 3, by decide⟩
    qEq projNormSq ⟨1, 6, by decide⟩ ∧
    qEq basisTrace qOne ∧
    qEq avgRayleigh ⟨1, 3, by decide⟩ ∧
    qEq (qSub qOne avgRayleigh) ⟨2, 3, by decide⟩ := by
  intros
  decide
