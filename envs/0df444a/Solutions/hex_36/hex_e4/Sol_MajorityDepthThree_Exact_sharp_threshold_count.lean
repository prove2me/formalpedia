-- Prove2me | solution 1 for MajorityDepthThree.Exact.sharp_threshold_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:30:08.82829+00:00
-- url     : https://prove2.me/submissions/e03adfc9-d589-4402-9699-04d4a2f3a31a

import Theorems.hex_fb.hex_a2.Thm_MajorityDepthThree_Exact_simultaneous_cover_bounds
import Theorems.hex_07.hex_6b.Thm_MajorityDepthThree_Exact_count_le_partition_sum
import Theorems.hex_67.hex_48.Thm_MajorityDepthThree_Exact_Glue_weak_duality
import Theorems.hex_79.hex_cc.Thm_MajorityDepthThree_Exact_Glue_padded_majority

set_option autoImplicit false

namespace MajorityDepthThree.Exact.M10Aux

open MajorityDepthThree.Exact

lemma p_pos : 0 < p := by unfold p; positivity

lemma p_sq : p ^ 2 = 3 / 2 := by
  unfold p; rw [Real.sq_sqrt]; norm_num

lemma two_r_inv : (2 * r)⁻¹ = q := by
  unfold r q; field_simp

lemma r_pos : 0 < r := by unfold r; exact div_pos p_pos two_pos

/-- `p ^ m = (3/2)^(m/2)` as real powers. -/
lemma p_pow (m : ℕ) : p ^ m = (3 / 2 : ℝ) ^ ((m : ℝ) / 2) := by
  unfold p
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

lemma counting_eq (n t : ℕ) (ht : t ≤ n) :
    r ^ (-(t : ℤ)) * p ^ n = countingBound n t := by
  unfold countingBound
  have hp := p_pos
  rw [← p_pow (n - t)]
  have hn : p ^ n = p ^ t * p ^ (n - t) := by rw [← pow_add]; congr 1; omega
  rw [hn, zpow_neg, zpow_natCast]
  unfold r
  rw [div_pow]
  field_simp

lemma positivePart_props {n : ℕ} (F : CNF (Fin n)) (hv : ValidCNF Finset.univ F)
    (hw : Width 3 F) :
    ValidCNF Finset.univ (positivePart F) ∧ Monotone (positivePart F) ∧
      Width 3 (positivePart F) := by
  refine ⟨fun c hc => hv c (Finset.mem_filter.mp hc).1, fun c hc => (Finset.mem_filter.mp hc).2,
    fun c hc => hw c (Finset.mem_filter.mp hc).1⟩

lemma part1 (n t : ℕ) (F : CNF (Fin n)) (ht : t ≤ n) (hv : ValidCNF Finset.univ F)
    (hw : Width 3 F) (hth : Threshold Finset.univ F t) :
    (theta Finset.univ F t : ℝ) ≤ countingBound n t := by
  have h1 := count_le_partition_sum Finset.univ F t hv hth r r_pos
  have h2 := Glue.weak_duality Finset.univ F hv hw r r_pos
  rw [two_r_inv] at h2
  obtain ⟨hv', hm', hw'⟩ := positivePart_props F hv hw
  have h3 := (simultaneous_cover_bounds Finset.univ (positivePart F) hv' hm' hw').1
  have hc0 : c₀ = 1 := rfl
  rw [hc0, one_mul, Finset.card_univ, Fintype.card_fin] at h3
  have hrz : 0 ≤ r ^ (-(t : ℤ)) := zpow_nonneg r_pos.le _
  calc (theta Finset.univ F t : ℝ) ≤ r ^ (-(t : ℤ)) * partitionSum Finset.univ F r := h1
    _ ≤ r ^ (-(t : ℤ)) * p ^ n := mul_le_mul_of_nonneg_left (h2.trans h3) hrz
    _ = countingBound n t := counting_eq n t ht

lemma central_le (n : ℕ) : countingBound n (n / 2) ≤ (6 : ℝ) ^ ((n : ℝ) / 4) := by
  unfold countingBound
  have h6 : (6 : ℝ) ^ ((n : ℝ) / 4) = (2 : ℝ) ^ ((n : ℝ) / 2) * (3 / 2 : ℝ) ^ ((n : ℝ) / 4) := by
    rw [show (6 : ℝ) = 4 * (3 / 2) by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  rw [h6]
  set t := n / 2 with ht
  have hcast : ((n - t : ℕ) : ℝ) = (n : ℝ) - t := by
    rw [Nat.cast_sub (by omega)]
  rw [hcast, ← Real.rpow_natCast (2 : ℝ) t]
  -- x = n/2 - t ∈ [0, 1/2]
  set x : ℝ := (n : ℝ) / 2 - t with hx
  have hx0 : 0 ≤ x := by
    rw [hx]; have : (t : ℝ) * 2 ≤ n := by exact_mod_cast (by omega : t * 2 ≤ n)
    linarith
  have e1 : (2 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ x := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hx]; ring
  have e2 : (3 / 2 : ℝ) ^ (((n : ℝ) - t) / 2) =
      (3 / 2 : ℝ) ^ ((n : ℝ) / 4) * (3 / 2 : ℝ) ^ (x / 2) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hx]; ring
  rw [e1, e2]
  have key : (3 / 2 : ℝ) ^ (x / 2) ≤ (2 : ℝ) ^ x := by
    calc (3 / 2 : ℝ) ^ (x / 2) ≤ (4 : ℝ) ^ (x / 2) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ x := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
  have hA : 0 < (2 : ℝ) ^ (t : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hB : 0 < (3 / 2 : ℝ) ^ ((n : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have := mul_le_mul_of_nonneg_left key (mul_pos hA hB).le
  nlinarith [this]

end MajorityDepthThree.Exact.M10Aux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.M10Aux

theorem solution  :
    (∀ (n t : ℕ) (F : CNF (Fin n)), t ≤ n → ValidCNF Finset.univ F →
      Width 3 F → Threshold Finset.univ F t →
      (theta Finset.univ F t : ℝ) ≤ countingBound n t) ∧
    (∀ (n : ℕ) (F : CNF (Fin n)), ValidCNF Finset.univ F → Width 3 F →
      Threshold Finset.univ F (n / 2) →
      (theta Finset.univ F (n / 2) : ℝ) ≤ (6 : ℝ) ^ ((n : ℝ) / 4)) ∧
    (∀ n : ℕ, 4 ∣ n → ∃ F : CNF (Fin n),
      ValidCNF Finset.univ F ∧ Width 3 F ∧ Monotone F ∧ Threshold Finset.univ F (n / 2) ∧
      (theta Finset.univ F (n / 2) : ℝ) = (6 : ℝ) ^ ((n : ℝ) / 4)) := by
  refine ⟨fun n t F ht hv hw hth => part1 n t F ht hv hw hth,
    fun n F hv hw hth => (part1 n (n / 2) F (Nat.div_le_self _ _) hv hw hth).trans (central_le n),
    fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨h1, h2, h3, h4, h5⟩ := Glue.padded_majority (4 * k)
  have hu : majorityThreshold (4 * k) = 4 * k / 2 := by unfold majorityThreshold; omega
  refine ⟨paddedMajorityCNF (4 * k), h1, h2, h3, hu ▸ h4, ?_⟩
  rw [← hu, h5]
  have : 4 * k / 4 = k := by omega
  rw [this]
  push_cast
  rw [show (4 * (k : ℝ)) / 4 = (k : ℕ) by ring, Real.rpow_natCast]
