-- Prove2me | solution 1 for ExpBias.OwnBias.wBiased_responses
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:11.726353+00:00
-- url     : https://prove2.me/submissions/38a5a8b1-0299-476c-8703-971edf3b8870

import Mathlib
import Definitions.hex_98.hex_b8.Def_ExpBias_OwnBias_Model

open ExpBias.OwnBias

theorem solution (P : Params) (hP : P.Standing) :
    joint P (wBiased P) true false * P.vW + joint P (wBiased P) false false * P.vN <
        sigProb P (wBiased P) false * P.vS ∧
    (P.vS < postW P (wBiased P) true * P.vW + (1 - postW P (wBiased P) true) * P.vN ↔
        (1 - lam P) * (P.vS - P.vN) / (P.vW - P.vS + (1 - lam P) * (P.vS - P.vN)) < P.p) ∧
    (1 - lam P) * (P.vS - P.vN) / (P.vW - P.vS + (1 - lam P) * (P.vS - P.vN)) < pHat P := by
  have hl : 0 < lam P := sub_pos.mpr hP.one_lt_Lam
  have hq : 0 < 1 - lam P := by unfold lam; linarith only [hP.Lam_lt_two]
  have hp : 0 < 1 - P.p := sub_pos.mpr hP.p_lt_one
  have hA := sub_pos.mpr hP.vS_lt_vW
  have hB := sub_pos.mpr hP.vN_lt_vS
  have hD := add_pos hA (mul_pos hq hB)
  refine ⟨?_, ?_, ?_⟩
  · simp [sigProb, joint, wBiased]
    exact mul_lt_mul_of_pos_left hP.vN_lt_vS (mul_pos hp hl)
  · have hw := add_pos hP.p_pos (mul_pos hp hq)
    simp [postW, sigProb, joint, wBiased]
    rw [div_lt_iff₀ hD]
    field_simp
    constructor <;> intro h <;> linarith only [h]
  · have hWN := sub_pos.mpr (hP.vN_lt_vS.trans hP.vS_lt_vW)
    rw [pHat, div_lt_div_iff₀ hD hWN]
    linarith only [mul_pos (mul_pos hl hA) hB]
