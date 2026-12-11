-- Prove2me | solution 1 for WignerMomentMagic.T12_holder_k2_w2_w4_universal
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:51.551282+00:00
-- url     : https://prove2.me/submissions/d9af68a6-50cb-4740-8437-044d801c50f7

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Mathlib.Tactic

open WignerMomentMagic

def aSS (w f g : ℤ → ℤ) (xs : List ℤ) : ℤ := (xs.map (fun x => w x * f x * g x)).sum

theorem aL1 (w f g : ℤ → ℤ) (hw : ∀ x, 0 ≤ w x) (a b : ℤ) (xs : List ℤ) :
    0 ≤ a ^ 2 * aSS w g g xs + b ^ 2 * aSS w f f xs - 2 * a * b * aSS w f g xs := by
  induction xs with
  | nil => simp [aSS]
  | cons x xs ih =>
    simp only [aSS, List.map_cons, List.sum_cons] at ih ⊢
    nlinarith [mul_nonneg (hw x) (sq_nonneg (a * g x - b * f x))]

theorem aCS (w f g : ℤ → ℤ) (hw : ∀ x, 0 ≤ w x) (xs : List ℤ) :
    aSS w f g xs ^ 2 ≤ aSS w f f xs * aSS w g g xs := by
  induction xs with
  | nil => simp [aSS]
  | cons x xs ih =>
    have h1 := aL1 w f g hw (f x) (g x) xs
    simp only [aSS, List.map_cons, List.sum_cons] at ih h1 ⊢
    nlinarith [mul_nonneg (hw x) h1, hw x]

theorem aipow (x : ℤ) (k : ℕ) : ipowInt x k = x ^ k := by
  induction k with
  | zero => simp [ipowInt]
  | succ k ih => simp [ipowInt, ih, pow_succ]; ring

theorem asumPow (k : ℕ) (xs : List ℤ) : sumPow k xs = (xs.map (fun x => x ^ k)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumPow, ih, aipow]

theorem asumAbs (xs : List ℤ) : sumAbs xs = (xs.map (fun x => |x|)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumAbs, ih, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [abs_of_neg h]
    · rw [abs_of_nonneg (not_lt.mp h)]

theorem aT13 (xs : List ℤ) : sumPow 4 xs * sumPow 4 xs ≤ sumPow 2 xs * sumPow 6 xs := by
  have h := aCS (fun _ => 1) (fun x => x) (fun x => x ^ 3) (fun _ => zero_le_one) xs
  have e1 : aSS (fun _ => 1) (fun x => x) (fun x => x ^ 3) xs = sumPow 4 xs := by
    rw [asumPow, aSS]; congr 1; apply List.map_congr_left; intro x _; ring
  have e2 : aSS (fun _ => 1) (fun x => x) (fun x => x) xs = sumPow 2 xs := by
    rw [asumPow, aSS]; congr 1; apply List.map_congr_left; intro x _; ring
  have e3 : aSS (fun _ => 1) (fun x => x ^ 3) (fun x => x ^ 3) xs = sumPow 6 xs := by
    rw [asumPow, aSS]; congr 1; apply List.map_congr_left; intro x _; ring
  rw [e1, e2, e3] at h; nlinarith [h]

theorem solution (xs : List Int) :
    sumPow 2 xs * sumPow 2 xs * sumPow 2 xs ≤ sumAbs xs * sumAbs xs * sumPow 4 xs := by 
  -- step 1: (Σ x²)² ≤ Σ|x| · Σ|x|³  (weighted CS, weight |x|)
  have c1 := aCS (fun x => |x|) (fun _ => 1) (fun x => |x|) (fun x => abs_nonneg x) xs
  -- step 2: (Σ|x|³)² ≤ Σx² · Σx⁴
  have c2 := aCS (fun _ => 1) (fun x => |x|) (fun x => x ^ 2) (fun _ => zero_le_one) xs
  set S2 := sumPow 2 xs
  set S4 := sumPow 4 xs
  set Sa := sumAbs xs
  set S3 := aSS (fun _ => 1) (fun x => |x|) (fun x => x ^ 2) xs
  have e1 : aSS (fun x => |x|) (fun _ => 1) (fun x => |x|) xs = S2 := by
    simp only [S2, asumPow, aSS]; congr 1; apply List.map_congr_left; intro x _
    simp only [mul_one]; rw [← sq, sq_abs]
  have e2 : aSS (fun x => |x|) (fun _ => 1) (fun _ => 1) xs = Sa := by
    simp only [Sa, asumAbs, aSS]; congr 1; apply List.map_congr_left; intro x _; ring
  have e3 : aSS (fun x => |x|) (fun x => |x|) (fun x => |x|) xs = S3 := by
    simp only [S3, aSS]; congr 1; apply List.map_congr_left; intro x _
    rw [show x ^ 2 = |x| * |x| by rw [← sq, sq_abs]]; ring
  have e4 : aSS (fun _ => 1) (fun x => |x|) (fun x => |x|) xs = S2 := by
    simp only [S2, asumPow, aSS]; congr 1; apply List.map_congr_left; intro x _
    rw [one_mul, ← sq, sq_abs]
  have e5 : aSS (fun _ => 1) (fun x => x ^ 2) (fun x => x ^ 2) xs = S4 := by
    simp only [S4, asumPow, aSS]; congr 1; apply List.map_congr_left; intro x _; ring
  rw [e1, e2, e3] at c1
  rw [e4, e5] at c2
  have hS2 : 0 ≤ S2 := by
    simp only [S2, asumPow]; exact List.sum_nonneg (fun y hy => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity)
  have hSa : 0 ≤ Sa := by
    simp only [Sa, asumAbs]; exact List.sum_nonneg (fun y hy => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity)
  have hS4 : 0 ≤ S4 := by
    simp only [S4, asumPow]; exact List.sum_nonneg (fun y hy => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity)
  have hS3 : 0 ≤ S3 := by
    simp only [S3, aSS]; exact List.sum_nonneg (fun y hy => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity)
  -- S2^4 ≤ Sa² S3² ≤ Sa² S2 S4
  have h4 : S2 ^ 4 ≤ Sa ^ 2 * (S2 * S4) := by
    have : (S2 ^ 2) ^ 2 ≤ (Sa * S3) ^ 2 := pow_le_pow_left₀ (by positivity) c1 2
    calc S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
      _ ≤ (Sa * S3) ^ 2 := this
      _ = Sa ^ 2 * S3 ^ 2 := by ring
      _ ≤ Sa ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left c2 (by positivity)
  rcases hS2.lt_or_eq with hp | h0
  · have : S2 * (S2 * S2 * S2) ≤ S2 * (Sa * Sa * S4) := by nlinarith
    nlinarith [le_of_mul_le_mul_left this hp]
  · rw [← h0]; simp; positivity
