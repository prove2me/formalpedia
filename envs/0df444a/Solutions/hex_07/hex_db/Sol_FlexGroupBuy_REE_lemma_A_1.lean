-- Prove2me | solution 1 for FlexGroupBuy.REE.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:42.493608+00:00
-- url     : https://prove2.me/submissions/1034f37d-9510-4915-a2b5-0b9bff2eee3d

import Mathlib
import Definitions.hex_6d.hex_0b.Def_FlexGroupBuy_REE_Model

open FlexGroupBuy.REE

theorem solution (theta : ℝ) (htheta : theta ≠ 1) (N : ℕ) (v p r c : ℝ) (hc : 0 < c)
    (w : ℕ → ℝ) (hw : MonotoneOn w (Set.Icc 1 N)) (n : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hIR : theta * v - p - c * w n ≥ 0) (hIC : theta * v - p - c * w n ≥ v - r) :
    ∀ n' : ℕ, 1 ≤ n' → n' ≤ n →
      theta * v - p - c * w n' ≥ 0 ∧ theta * v - p - c * w n' ≥ v - r := by
  intro n' hn'1 hn'n
  have hwait : w n' ≤ w n := hw ⟨hn'1, hn'n.trans hnN⟩ ⟨hn1, hnN⟩ hn'n
  have hpayoff : theta * v - p - c * w n ≤ theta * v - p - c * w n' :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hwait hc.le) _
  exact ⟨hIR.trans hpayoff, hIC.trans hpayoff⟩
