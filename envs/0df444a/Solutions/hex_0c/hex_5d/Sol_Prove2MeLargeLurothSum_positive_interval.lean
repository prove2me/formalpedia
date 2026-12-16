-- Prove2me | solution 1 for Prove2MeLargeLurothSum.positive_interval
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T21:08:46.298825+00:00
-- url     : https://prove2.me/submissions/bf93b38f-5101-4560-91e8-4d1b0b178b3f

import Definitions.hex_72.hex_fb.Def_Prove2MeLargeLurothSum
import Mathlib

namespace LLSSol

open Prove2MeLargeLurothSum Finset Filter Topology

noncomputable def dig (z P : ℝ) : ℕ := ⌊P / z⌋₊ + 1

noncomputable def step (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 - s.2.1 / dig s.1 s.2.1, s.2.2,
    s.2.1 / ((dig s.1 s.2.1 : ℝ) * ((dig s.1 s.2.1 : ℝ) - 1)))

noncomputable def st (x : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (x, 1, 1)
  | n + 1 => step (st x n)

noncomputable def c (x : ℝ) (n : ℕ) : ℕ := dig (st x n).1 (st x n).2.1

noncomputable def inc (x : ℝ) (n : ℕ) : ℝ := (st x n).2.1 / c x n

theorem key {z P Q : ℝ} (hz : 0 < z) (hzP : z ≤ P) (hzQ : z ≤ Q) :
    2 ≤ dig z P ∧ 0 < z - P / dig z P ∧
    z - P / dig z P ≤ P / ((dig z P : ℝ) * ((dig z P : ℝ) - 1)) ∧
    z - P / dig z P ≤ z / dig z P ∧ dig z P + 1 ≤ dig (z - P / dig z P) Q := by
  set m := ⌊P / z⌋₊ with hm
  have hd : (dig z P : ℝ) = m + 1 := by simp [dig, hm]
  have h1 : (m : ℝ) ≤ P / z := Nat.floor_le (div_nonneg (by linarith) hz.le)
  have h2 : P / z < m + 1 := Nat.lt_floor_add_one _
  have h1' : (m : ℝ) * z ≤ P := by rwa [le_div_iff₀ hz] at h1
  have h2' : P < (m + 1) * z := by rwa [div_lt_iff₀ hz] at h2
  have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hz]; linarith)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hpos : (0:ℝ) < m + 1 := by linarith
  have e1 : P / (m + 1) < z := by rw [div_lt_iff₀ hpos]; linarith
  have e2 : z - P / (m + 1) ≤ z / (m + 1) := by
    have : z - P / (m + 1) = (z * (m + 1) - P) / (m + 1) := by field_simp
    rw [this, div_le_div_iff_of_pos_right hpos]; nlinarith
  rw [hd]
  refine ⟨by simp only [dig]; omega, by linarith, ?_, e2, ?_⟩
  · rw [show (m:ℝ) + 1 - 1 = m by ring, sub_le_iff_le_add]
    have hm0 : (0:ℝ) < m := by linarith
    have : P / ((m + 1) * m) + P / (m + 1) = P / m := by field_simp; ring
    rw [this, le_div_iff₀ hm0]; linarith
  · have hz' : 0 < z - P / (m + 1) := by linarith
    have : ((dig z P : ℕ) : ℝ) ≤ Q / (z - P / (m + 1)) := by
      rw [le_div_iff₀ hz', hd]
      have := e2
      rw [le_div_iff₀ hpos] at this
      nlinarith
    have := Nat.le_floor this
    simp only [dig] at this ⊢
    omega

theorem inv {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (n : ℕ) :
    0 < (st x n).1 ∧ (st x n).1 ≤ (st x n).2.1 ∧ (st x n).1 ≤ (st x n).2.2 := by
  induction n with
  | zero => simp only [st]; exact ⟨hx0, hx1, hx1⟩
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    obtain ⟨-, a, b, -, -⟩ := key h0 h1 h2
    simp only [st, step]
    refine ⟨a, ?_, b⟩
    have : (st x n).2.1 / (dig (st x n).1 (st x n).2.1 : ℝ) ≥ 0 :=
      div_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith

theorem z_succ (x : ℝ) (n : ℕ) : (st x (n + 1)).1 = (st x n).1 - inc x n := rfl

theorem decay {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (n : ℕ) : (st x n).1 ≤ x * (1 / 2) ^ n := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := inv hx0 hx1 n
    obtain ⟨hd2, -, -, b, -⟩ := key h0 h1 h2
    have hd : (2 : ℝ) ≤ dig (st x n).1 (st x n).2.1 := by exact_mod_cast hd2
    have : (st x n).1 / dig (st x n).1 (st x n).2.1 ≤ (st x n).1 / 2 :=
      div_le_div_of_nonneg_left h0.le (by norm_num) hd
    simp only [st, step]
    rw [pow_succ]
    nlinarith

theorem c_succ {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (n : ℕ) : c x n + 1 ≤ c x (n + 1) := by
  obtain ⟨h0, h1, h2⟩ := inv hx0 hx1 n
  exact (key h0 h1 h2).2.2.2.2

theorem c_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (n : ℕ) : c x 0 + n ≤ c x n := by
  induction n with
  | zero => simp
  | succ n ih => have := c_succ hx0 hx1 n; omega

theorem partial_sum (x : ℝ) (N : ℕ) : ∑ i ∈ range N, inc x i = x - (st x N).1 := by
  induction N with
  | zero => simp [st]
  | succ N ih => rw [sum_range_succ, ih, z_succ]; ring

theorem inc_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (n : ℕ) : 0 ≤ inc x n := by
  obtain ⟨h0, h1, -⟩ := inv hx0 hx1 n
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem hasSum_inc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : HasSum (inc x) x := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (inc_nonneg hx0 hx1)]
  simp only [partial_sum]
  have hz : Tendsto (fun N => (st x N).1) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ => x * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul x
      simpa using this
    exact squeeze_zero (fun n => (inv hx0 hx1 n).1.le) (decay hx0 hx1) ht
  simpa using (tendsto_const_nhds (x := x)).sub hz

theorem scale_two (x : ℝ) (n : ℕ) :
    (st x (n + 2)).2.1 = (st x n).2.1 / ((c x n : ℝ) * ((c x n : ℝ) - 1)) := rfl

theorem scale_even (x : ℝ) (i : ℕ) :
    (st x (2 * i)).2.1 = ∏ j ∈ range i, ((c x (2 * j) : ℝ) * ((c x (2 * j) : ℝ) - 1))⁻¹ := by
  induction i with
  | zero => simp [st]
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, scale_two, ih, prod_range_succ, div_eq_mul_inv]

theorem scale_odd (x : ℝ) (i : ℕ) :
    (st x (2 * i + 1)).2.1 =
      ∏ j ∈ range i, ((c x (2 * j + 1) : ℝ) * ((c x (2 * j + 1) : ℝ) - 1))⁻¹ := by
  induction i with
  | zero => simp [st, step]
  | succ i ih =>
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by ring, scale_two, ih, prod_range_succ,
      div_eq_mul_inv]

theorem term_eq (x : ℝ) (f : ℕ → ℕ) (hf : ∀ i, (st x (f i)).2.1 =
      ∏ j ∈ range i, ((c x (f j) : ℝ) * ((c x (f j) : ℝ) - 1))⁻¹) (i : ℕ) :
    (((c x (f i) : ℕ) : ℝ) * ∏ j ∈ range i, ((c x (f j) : ℕ) : ℝ) * (((c x (f j) : ℕ) : ℝ) - 1))⁻¹ =
      inc x (f i) := by
  rw [inc, hf i, mul_inv, prod_inv_distrib, div_eq_mul_inv, mul_comm]

end LLSSol

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    Set.Ioc 0 (1 / ((k : ℝ) - 1)) ⊆ Prove2MeLargeLurothSum.setSum
      (Prove2MeLargeLurothSum.lowerDigitSet k) (Prove2MeLargeLurothSum.lowerDigitSet k) := by
  open LLSSol Prove2MeLargeLurothSum in
  rintro x ⟨hx0, hx1⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hxle : x ≤ 1 := hx1.trans (by rw [div_le_one (by linarith)]; exact hk1)
  have hc0 : k ≤ c x 0 := by
    have : ((k - 1 : ℕ) : ℝ) ≤ 1 / x := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, le_div_iff₀ hx0]
      rw [le_div_iff₀ (by linarith)] at hx1
      linarith
    have := Nat.le_floor this
    simp only [c, dig, st, one_div] at this ⊢
    omega
  have hdig : ∀ n, 2 ≤ c x n ∧ k ≤ c x n := fun n => by
    have := c_ge hx0 hxle n; omega
  have hs := hasSum_inc hx0 hxle
  have hse : Summable (fun i => inc x (2 * i)) :=
    hs.summable.comp_injective (fun a b h => by simpa using h)
  have hso : Summable (fun i => inc x (2 * i + 1)) :=
    hs.summable.comp_injective (fun a b h => by simpa using h)
  refine ⟨lurothValue (fun i => c x (2 * i)), ⟨_, fun i => hdig _, rfl⟩,
    lurothValue (fun i => c x (2 * i + 1)), ⟨_, fun i => hdig _, rfl⟩, ?_⟩
  unfold lurothValue
  rw [tsum_congr (term_eq x (fun i => 2 * i) (scale_even x)),
    tsum_congr (term_eq x (fun i => 2 * i + 1) (scale_odd x)), tsum_even_add_odd hse hso,
    hs.tsum_eq]
