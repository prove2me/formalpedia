-- Prove2me | solution 1 for RleRelaxationV3.spectral_moments_at_optimum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:55:45.416517+00:00
-- url     : https://prove2.me/submissions/b3ca204c-3839-4356-b06c-6a58df53955b

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution :
    let trG : Q :=
      qAdd (qAdd (qOfInt 5) (qMul (qOfInt 2) ⟨21, 25, by decide⟩))
           (qAdd (qMul (qOfInt 6) ⟨24, 25, by decide⟩) (qMul (qOfInt 7) ⟨27, 25, by decide⟩))
    let frobG : Q :=
      qAdd (qAdd (qOfInt 5) (qMul (qOfInt 2) (qSq ⟨21, 25, by decide⟩)))
           (qAdd (qMul (qOfInt 6) (qSq ⟨24, 25, by decide⟩)) (qMul (qOfInt 7) (qSq ⟨27, 25, by decide⟩)))
    let d2_from_frob : Q := qSub qOne (qMul ⟨1, 60, by decide⟩ (qSub frobG (qOfInt 20)))
    qEq trG (qOfInt 20) ∧
    qEq d2_from_frob ⟨6239, 6250, by decide⟩ := by
  intros
  decide
