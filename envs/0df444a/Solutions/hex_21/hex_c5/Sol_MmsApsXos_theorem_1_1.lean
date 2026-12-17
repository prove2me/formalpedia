-- Prove2me | solution 1 for MmsApsXos.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:28:16.107757+00:00
-- url     : https://prove2.me/submissions/5ad52fc1-e748-444a-b49c-7cb86f426e44

import Theorems.hex_02.hex_45.Thm_MmsApsXos_theorem_1_2
import Theorems.hex_e8.hex_fe.Thm_MmsApsXos_mms_le_anyPriceDual
theorem solution :
    ∃ α : ℝ, 11 / 40 < α ∧ ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n →
      ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
        ∃ P : Fin m → Fin n, ∀ i,
          α * LittleCharity.MMS.mms (v i) n Finset.univ ≤
            v i (AnyPriceShare.Bidding.allocBundle P i) := by
  obtain ⟨α,hα,N,hN⟩ := MmsApsXos.theorem_1_2
  refine ⟨α,hα,max N 1,?_⟩
  intro n hn m v hv
  obtain ⟨P,hP⟩ := hN n (by omega) m v hv
  exact ⟨P,fun i => (mul_le_mul_of_nonneg_left (MmsApsXos.mms_le_anyPriceDual
    (by omega) (v i) _) (by linarith : 0 ≤ α)).trans (hP i)⟩
