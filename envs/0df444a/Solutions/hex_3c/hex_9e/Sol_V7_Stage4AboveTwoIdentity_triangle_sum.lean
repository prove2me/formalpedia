-- Prove2me | solution 1 for V7.Stage4AboveTwoIdentity.triangle_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:27:05.08353+00:00
-- url     : https://prove2.me/submissions/47ddf42c-7e3c-4e54-aa94-d09aec48dec0

import Definitions.hex_23.hex_74.Def_V7_Proofs_Stage4AboveTwo_WeightBalance
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_2d.hex_d3.Def_V7_Proofs_Stage4AboveTwo_Identity
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoIdentity
namespace V7.Stage4AboveTwoIdentity
theorem _root_.solution {E : Type*} [AddCommMonoid E]
    (f : ℕ → ℕ → E) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      ∑ l ∈ Finset.range (n - j + 1), f (j + l) j) =
    ∑ r ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (r + 1), f r j := by
  induction n with
  | zero => simp
  | succ n ih =>
    change
      (∑ j ∈ Finset.range (n + 2),
        ∑ l ∈ Finset.range (n + 1 - j + 1), f (j + l) j) =
      ∑ r ∈ Finset.range (n + 2),
        ∑ j ∈ Finset.range (r + 1), f r j
    rw [Finset.sum_range_succ _ (n + 1),
      Finset.sum_range_succ _ (n + 1)]
    have hlast :
        (∑ l ∈ Finset.range (n + 1 - (n + 1) + 1), f (n + 1 + l) (n + 1)) =
          f (n + 1) (n + 1) := by simp
    rw [hlast]
    have hsplit :
        (∑ j ∈ Finset.range (n + 1),
          ∑ l ∈ Finset.range (n + 1 - j + 1), f (j + l) j) =
        (∑ j ∈ Finset.range (n + 1),
          ∑ l ∈ Finset.range (n - j + 1), f (j + l) j) +
        ∑ j ∈ Finset.range (n + 1), f (n + 1) j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < n + 1 := Finset.mem_range.mp hj
      have hjn : j ≤ n := by omega
      have hsize : n + 1 - j + 1 = (n - j + 1) + 1 := by omega
      rw [hsize, Finset.sum_range_succ]
      rw [show j + (n - j + 1) = n + 1 by omega]
    rw [hsplit, ih]
    rw [Finset.sum_range_succ (fun j => f (n + 1) j) (n + 1)]
    ac_rfl
end V7.Stage4AboveTwoIdentity
