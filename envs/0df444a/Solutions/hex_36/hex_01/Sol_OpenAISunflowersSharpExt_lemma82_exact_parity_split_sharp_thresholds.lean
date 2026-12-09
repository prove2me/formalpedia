-- Prove2me | solution 1 for OpenAISunflowersSharpExt.lemma82_exact_parity_split_sharp_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:08:24.750861+00:00
-- url     : https://prove2.me/submissions/0b9d3978-ff7e-4535-bcdb-fd285d7db27c

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_c5.hex_bc.Thm_OpenAISunflowersSharpExt_mul_sq_eq
import Theorems.hex_42.hex_6d.Thm_OpenAISunflowersSharpExt_sq_add_int

open OpenAISunflowersSharpExt

theorem solution
    (k m q r0 ty tx : Int) (hk : 0 ≤ k)
    (hr0_lo : 0 ≤ r0) (hr0_hi : r0 < k + 1)
    (hdiv : m - 1 = q * (k + 1) + r0)
    (hty : k + 1 ≤ ty) (htx : tx ≤ k) :
    let a0 := k + 1
    let d := q + 1
    -- Part 1: Even n = 2*k (k >= 1) exact tail threshold m >= k^2 + 1 + failure at m = k^2
    (1 ≤ k →
      (k * k + 1 ≤ m →
          m - 1 < ty * d ∧ tx * d ≤ m - 1 ∧ 1 ≤ 2 * (m - 1) - (2 * k) * d + 1) ∧
      (m = k * k → m - 1 < k * d)) ∧
    -- Part 2: Odd n = 2*k + 1 (k >= 0) exact tail threshold m >= 2*k^2 + 2*k + 2 + failure at m = 2*k^2 + 2*k + 1
    ((2 * (k * k) + 2 * k + 2 ≤ m →
        m - 1 < ty * d ∧ tx * d ≤ m - 1 ∧ 1 ≤ 2 * (m - 1) - (2 * k + 1) * d + 1) ∧
     (m = 2 * (k * k) + 2 * k + 1 → 2 * (m - 1) < (2 * k + 1) * d)) ∧
    -- Part 3: Unconditional absolute minimum over ALL d' >= 1 + explicit attainment witnesses
    ((1 ≤ k →
        (∀ d' m' : Int, 1 ≤ d' → k * d' ≤ m' - 1 → k + 1 ≤ m') ∧
        ((k + 1) - 1 < a0 * 1 ∧ k * 1 ≤ (k + 1) - 1 ∧ 1 ≤ 2 * ((k + 1) - 1) - (2 * k) * 1 + 1)) ∧
     ((∀ d' m' : Int, 1 ≤ d' → m' ≤ a0 * d' → (2 * k + 1) * d' ≤ 2 * (m' - 1) → 2 * k + 2 ≤ m') ∧
      ((2 * k + 2) - 1 < a0 * 2 ∧ k * 2 ≤ (2 * k + 2) - 1 ∧ 1 ≤ 2 * ((2 * k + 2) - 1) - (2 * k + 1) * 2 + 1))) := by
  intro a0 d
  have hwin : 0 < d → m - 1 < ty * d := by
    intro hd
    have h1 : (k + 1) * d ≤ ty * d := Int.mul_le_mul_of_nonneg_right hty (by omega)
    have h2 : (k + 1) * d = q * (k + 1) + (k + 1) := by
      change (k + 1) * (q + 1) = q * (k + 1) + (k + 1)
      rw [Int.mul_add, Int.mul_one, Int.mul_comm (k + 1) q]
    omega
  have hlos : 0 < d → k ≤ q + r0 → tx * d ≤ m - 1 := by
    intro hd hqr
    have h1 : tx * d ≤ k * d := Int.mul_le_mul_of_nonneg_right htx (by omega)
    have h2 : k * d = q * (k + 1) + k - q := by
      change k * (q + 1) = q * (k + 1) + k - q
      rw [Int.mul_add k q 1, Int.mul_one, Int.mul_add q k 1, Int.mul_one, Int.mul_comm k q]; omega
    omega
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hk1
    have hq_even : k * k + 1 ≤ m → k ≤ q + r0 := by
      intro hm
      have hrk : 0 ≤ r0 * k := Int.mul_nonneg hr0_lo (by omega)
      have hlhs : (k - 1) * (k + 1) = k * k - 1 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
      have hrhs : (q + r0) * (k + 1) = q * (k + 1) + r0 + r0 * k := by
        rw [Int.add_mul, Int.mul_add r0 k 1, Int.mul_one]; omega
      have hlt : (k - 1) * (k + 1) < (q + r0) * (k + 1) := by omega
      have hlt2 : k - 1 < q + r0 := Int.lt_of_mul_lt_mul_right hlt (by omega)
      omega
    refine ⟨?_, ?_⟩
    · intro hm
      have hqr := hq_even hm
      have hd : 0 < d := by omega
      refine ⟨hwin hd, hlos hd hqr, ?_⟩
      have h2kd : (2 * k) * d = 2 * (q * (k + 1)) + 2 * k - 2 * q := by
        change (2 * k) * (q + 1) = _
        rw [Int.mul_add (2 * k) q 1, Int.mul_one, Int.mul_add q k 1, Int.mul_one,
            Int.mul_add 2 (q * k) q, Int.mul_assoc 2 k q, Int.mul_comm k q]; omega
      omega
    · intro hmeq
      have hq_ge : k - 1 ≤ q := by
        have hlt : (k - 2) * (k + 1) < q * (k + 1) := by
          have he : (k - 2) * (k + 1) = k * k - k - 2 := by
            rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.mul_add]; omega
          omega
        have h2 := Int.lt_of_mul_lt_mul_right hlt (by omega)
        omega
      have hq_le : q ≤ k - 1 := by
        have hlt : q * (k + 1) < k * (k + 1) := by
          rw [Int.mul_add k k 1, Int.mul_one]; omega
        have h2 := Int.lt_of_mul_lt_mul_right hlt (by omega)
        omega
      have hd_eq : d = k := by omega
      rw [hd_eq]; omega
  · intro hm
    have hq_odd : 2 * k + 1 ≤ q + 2 * r0 ∧ k ≤ q + r0 := by
      have hrk : 0 ≤ r0 * (2 * k + 1) := Int.mul_nonneg hr0_lo (by omega)
      have hlhs : (2 * k) * (k + 1) = 2 * (k * k) + 2 * k := by
        rw [Int.mul_add, Int.mul_one, Int.mul_assoc 2 k k]
      have hrhs : (q + 2 * r0) * (k + 1) = q * (k + 1) + r0 + r0 * (2 * k + 1) := by
        rw [Int.add_mul, Int.mul_add (2 * r0) k 1, Int.mul_one,
            Int.mul_add r0 (2 * k) 1, Int.mul_one]
        have a1 : 2 * r0 * k = r0 * (2 * k) := by ac_rfl
        rw [a1]; omega
      have hlt : (2 * k) * (k + 1) < (q + 2 * r0) * (k + 1) := by omega
      have hlt2 : 2 * k < q + 2 * r0 := Int.lt_of_mul_lt_mul_right hlt (by omega)
      exact ⟨by omega, by omega⟩
    have ⟨hodd, hqr⟩ := hq_odd
    have hd : 0 < d := by omega
    refine ⟨hwin hd, hlos hd hqr, ?_⟩
    have hnd : (2 * k + 1) * d = 2 * (q * (k + 1)) + 2 * k + 1 - q := by
      change (2 * k + 1) * (q + 1) = _
      rw [Int.add_mul (2 * k) 1 (q + 1), Int.one_mul, Int.mul_add (2 * k) q 1, Int.mul_one,
          Int.mul_add q k 1, Int.mul_one, Int.mul_add 2 (q * k) q,
          Int.mul_assoc 2 k q, Int.mul_comm k q]; omega
    omega
  · intro hmeq
    have hq_ge : 2 * k ≤ q := by
      have hlt : (2 * k - 1) * (k + 1) < q * (k + 1) := by
        have he : (2 * k - 1) * (k + 1) = 2 * (k * k) + k - 1 := by
          rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_assoc 2 k k]; omega
        omega
      have h2 := Int.lt_of_mul_lt_mul_right hlt (by omega)
      omega
    have hq_le : q ≤ 2 * k := by
      have hlt : q * (k + 1) < (2 * k + 1) * (k + 1) := by
        have he : (2 * k + 1) * (k + 1) = 2 * (k * k) + 3 * k + 1 := by
          rw [Int.add_mul, Int.one_mul, Int.mul_add (2 * k) k 1, Int.mul_one, Int.mul_assoc 2 k k]; omega
        omega
      have h2 := Int.lt_of_mul_lt_mul_right hlt (by omega)
      omega
    have hd_eq : d = 2 * k + 1 := by omega
    rw [hd_eq, sq_add_int (2 * k) 1, mul_sq_eq 2 k]
    have h4 : (2 : Int) * 2 * (k * k) = 4 * (k * k) := by ac_rfl
    rw [h4]; omega
  · intro hk1
    refine ⟨?_, ?_⟩
    · intro d' m' hd' hlos'
      have hkd : k ≤ k * d' := by
        have := Int.mul_le_mul_of_nonneg_left hd' (by omega : 0 ≤ k)
        rw [Int.mul_one] at this; exact this
      omega
    · refine ⟨by omega, by omega, by omega⟩
  · refine ⟨?_, ?_⟩
    · intro d' m' _hd' h1 h2
      have ha : (2 * k + 1) * m' ≤ (2 * k + 1) * (a0 * d') :=
        Int.mul_le_mul_of_nonneg_left h1 (by omega)
      have hb : a0 * ((2 * k + 1) * d') ≤ a0 * (2 * (m' - 1)) :=
        Int.mul_le_mul_of_nonneg_left h2 (by omega)
      have hcomm : (2 * k + 1) * (a0 * d') = a0 * ((2 * k + 1) * d') := by ac_rfl
      have hdist1 : (2 * k + 1) * m' = 2 * (k * m') + m' := by
        rw [Int.add_mul, Int.one_mul, Int.mul_assoc 2 k m']
      have hdist2 : a0 * (2 * (m' - 1)) = 2 * (k * m') + 2 * m' - 2 * k - 2 := by
        change (k + 1) * (2 * (m' - 1)) = _
        rw [Int.add_mul, Int.one_mul, Int.mul_sub 2 m' 1, Int.mul_one, Int.mul_sub k (2 * m') 2]
        have hkm : k * (2 * m') = 2 * (k * m') := by ac_rfl
        rw [hkm]; omega
      omega
    · refine ⟨by omega, by omega, by omega⟩
