-- Prove2me | solution 2 for RleRelaxationV3.spectral_moments_at_optimum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:00:32.487228+00:00
-- url     : https://prove2.me/submissions/31f52e4e-2323-4a7e-bd32-ab45e9561241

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
  refine ⟨by decide, by decide⟩
