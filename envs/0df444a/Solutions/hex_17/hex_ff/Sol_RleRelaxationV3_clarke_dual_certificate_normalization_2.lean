-- Prove2me | solution 2 for RleRelaxationV3.clarke_dual_certificate_normalization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:00:49.349009+00:00
-- url     : https://prove2.me/submissions/b18d8056-cb13-45e6-9cd5-e32b70db3bb7

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution :
    let wEm_unif : Q := ⟨1, 15, by decide⟩
    let wEp_unif : Q := ⟨1, 5, by decide⟩
    let wB0_full : Q := ⟨9, 170, by decide⟩
    let wEm_full : Q := ⟨5, 102, by decide⟩
    let wEp_full : Q := ⟨5, 34, by decide⟩
    qPos wEm_unif ∧ qPos wEp_unif ∧
    qEq (qAdd (qMul (qOfInt 3) wEm_unif) (qMul (qOfInt 4) wEp_unif)) qOne ∧
    qPos wB0_full ∧ qPos wEm_full ∧ qPos wEp_full ∧
    qEq (qAdd (qMul (qOfInt 5) wB0_full)
              (qAdd (qMul (qOfInt 3) wEm_full) (qMul (qOfInt 4) wEp_full))) qOne ∧
    qEq (qMul (qOfInt 5) wB0_full) ⟨9, 34, by decide⟩ ∧
    qEq (qMul ⟨1, 3, by decide⟩ (qMul (qAdd (qMul (qOfInt 3) wEm_full) (qMul (qOfInt 4) wEp_full))
                                      ⟨27, 25, by decide⟩)) ⟨9, 34, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
