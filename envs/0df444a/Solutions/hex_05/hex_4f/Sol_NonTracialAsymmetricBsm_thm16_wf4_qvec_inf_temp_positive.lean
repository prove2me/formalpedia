-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm16_wf4_qvec_inf_temp_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:22:14.883285+00:00
-- url     : https://prove2.me/submissions/7661df35-6f99-4a20-80b4-0c0d08f79815

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (g : Int) (hg : 0 ≤ g) :
    wf4VecDetNum g g = ((((16 * g + 60) * g + 100) * g + 115) * g + 90) * g + 35 ∧
    wf4VecTrNum g g = (((12 * g + 32) * g + 43) * g + 40) * g + 27 ∧
    0 < wf4VecDetNum g g ∧ 0 < wf4VecTrNum g g := by
  have h1 : wf4VecDetNum g g = ((((16 * g + 60) * g + 100) * g + 115) * g + 90) * g + 35 := by
    unfold wf4VecDetNum; grind
  have h2 : wf4VecTrNum g g = (((12 * g + 32) * g + 43) * g + 40) * g + 27 := by
    unfold wf4VecTrNum; grind
  have hp1 : 0 ≤ ((((16 * g + 60) * g + 100) * g + 115) * g + 90) * g := by
    have t1 : 0 ≤ 16 * g + 60 := by omega
    have t2 : 0 ≤ (16 * g + 60) * g + 100 := by have := int_mul_nonneg t1 hg; omega
    have t3 : 0 ≤ ((16 * g + 60) * g + 100) * g + 115 := by have := int_mul_nonneg t2 hg; omega
    have t4 : 0 ≤ (((16 * g + 60) * g + 100) * g + 115) * g + 90 := by have := int_mul_nonneg t3 hg; omega
    exact int_mul_nonneg t4 hg
  have hp2 : 0 ≤ (((12 * g + 32) * g + 43) * g + 40) * g := by
    have t1 : 0 ≤ 12 * g + 32 := by omega
    have t2 : 0 ≤ (12 * g + 32) * g + 43 := by have := int_mul_nonneg t1 hg; omega
    have t3 : 0 ≤ ((12 * g + 32) * g + 43) * g + 40 := by have := int_mul_nonneg t2 hg; omega
    exact int_mul_nonneg t3 hg
  exact ⟨h1, h2, by omega, by omega⟩
