-- Prove2me | solution 1 for ResPCDegreeSize.Main.equations_55_56
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:17:31.435229+00:00
-- url     : https://prove2.me/submissions/4887636d-f781-4b65-92df-a7fc49c62a8f

import Mathlib
import Definitions.hex_db.hex_60.Def_ResPCDegreeSize_Main_PolynomialCalculus
import Definitions.hex_15.hex_34.Def_ResPCDegreeSize_Main_RankMaps
open MvPolynomial
open ResPCDegreeSize.Main

namespace ResPCDegreeSize.AuxS6

theorem Nn_le_two_choose (n : ℕ) : ∀ k : ℕ, 3 * k ≤ n → Nn n k ≤ 2 * n.choose k := by
  intro k
  induction k with
  | zero => intro _; simp [Nn]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hrec : Nn n (k + 1) = Nn n k + n.choose (k + 1) := by
      unfold Nn; rw [Finset.sum_range_succ]
    have hc := Nat.choose_succ_right_eq n k
    have h2 : 2 * n.choose k ≤ n.choose (k + 1) := by
      have : 2 * (k + 1) ≤ n - k := by omega
      have h3 : n.choose k * (2 * (k + 1)) ≤ n.choose k * (n - k) := Nat.mul_le_mul_left _ this
      have h4 : (2 * n.choose k) * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by
        rw [hc]; nlinarith
      exact Nat.le_of_mul_le_mul_right h4 (by omega)
    omega

theorem choose_ratio (n K : ℕ) (hKn : K ≤ n) : ∀ d : ℕ, d ≤ K →
    (n.choose (K - d) : ℝ) / (n.choose K : ℝ) =
      ∏ j ∈ Finset.range d, ((K : ℝ) - j) / ((n : ℝ) - K + j + 1) := by
  intro d
  induction d with
  | zero => intro _; simp [Nat.choose_pos hKn |>.ne']
  | succ d ih =>
    intro hd
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hpos : (0 : ℝ) < n.choose K := by exact_mod_cast Nat.choose_pos hKn
    -- C(n, m-1) * (n - m + 1) = C(n, m) * m with m = K - d
    have hc := Nat.choose_succ_right_eq n (K - (d + 1))
    have hm : K - (d + 1) + 1 = K - d := by omega
    rw [hm] at hc
    have hc' : (n.choose (K - d) : ℝ) * ((K - (d + 1) : ℕ) + 1 : ℕ) =
        (n.choose (K - (d + 1)) : ℝ) * ((n - (K - (d + 1)) : ℕ) : ℝ) := by
      rw [hm]; exact_mod_cast hc
    have e1 : (((K - (d + 1) : ℕ) + 1 : ℕ) : ℝ) = (K : ℝ) - d := by
      rw [hm]; push_cast [show d ≤ K by omega]; ring
    have e2 : (((n - (K - (d + 1))) : ℕ) : ℝ) = (n : ℝ) - K + d + 1 := by
      push_cast [show K - (d + 1) ≤ n by omega, show d + 1 ≤ K by omega]; ring
    rw [e1, e2] at hc'
    have hden : (0 : ℝ) < (n : ℝ) - K + d + 1 := by
      have : (K : ℝ) ≤ n := by exact_mod_cast hKn
      linarith
    field_simp
    nlinarith [hc']

end ResPCDegreeSize.AuxS6

open ResPCDegreeSize.AuxS6

theorem solution {p r n D w d K t : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (hd : d = (p - 1) * r) (hK : K = D / 4) (ht : t = D / (8 * (p - 1) * d))
    (hD : max (32 * (p - 1) ^ 2 * r) (8 * w) ≤ D) (hDn : D ≤ n) :
    8 * ((p - 1) * d * t) ≤ D ∧
    2 * d ≤ K ∧
    3 * K ≤ n ∧
    Nn n K ≤ 2 * n.choose K ∧
    (n.choose (K - d) : ℝ) / (2 * (n.choose K : ℝ)) ≤ (Nn n (K - d) : ℝ) / (Nn n K : ℝ) ∧
    (n.choose (K - d) : ℝ) / (2 * (n.choose K : ℝ)) =
      1 / 2 * ∏ j ∈ Finset.range d, ((K : ℝ) - j) / ((n : ℝ) - K + j + 1) ∧
    1 / 2 * ((K : ℝ) / (2 * n)) ^ d ≤
      1 / 2 * ∏ j ∈ Finset.range d, ((K : ℝ) - j) / ((n : ℝ) - K + j + 1) ∧
    1 / 2 * ((D : ℝ) / (16 * n)) ^ d ≤ 1 / 2 * ((K : ℝ) / (2 * n)) ^ d ∧
    (D : ℝ) / (32 * p * d) * ((D : ℝ) / (16 * n)) ^ d ≤ eta p n K d * t := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hP1 : 1 ≤ p - 1 := by omega
  have h32 : 32 * (p - 1) ^ 2 * r ≤ D := le_trans (le_max_left _ _) hD
  have hdd : d ≤ (p - 1) ^ 2 * r := by
    rw [hd]; exact Nat.mul_le_mul_right r (Nat.le_self_pow two_ne_zero _)
  have hd1 : 1 ≤ d := by rw [hd]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h32d : 32 * ((p - 1) * d) ≤ D := by
    have : (p - 1) * d = (p - 1) ^ 2 * r := by rw [hd]; ring
    rw [this]; linarith
  have h32d' : 32 * d ≤ D := le_trans (Nat.mul_le_mul_left 32 (Nat.le_mul_of_pos_left d (by omega))) h32d
  have h4K : 4 * K ≤ D := by rw [hK]; omega
  have h4K' : D ≤ 4 * K + 3 := by rw [hK]; omega
  have c1 : 8 * ((p - 1) * d * t) ≤ D := by
    have : 8 * ((p - 1) * d * t) = (8 * (p - 1) * d) * t := by ring
    rw [this, ht]; exact Nat.mul_div_le D _
  have c2 : 2 * d ≤ K := by omega
  have c3 : 3 * K ≤ n := by omega
  have c4 : Nn n K ≤ 2 * n.choose K := Nn_le_two_choose n K c3
  have hKn : K ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hCpos : (0 : ℝ) < n.choose K := by exact_mod_cast Nat.choose_pos hKn
  have hNpos : (0 : ℝ) < Nn n K := by
    have : 1 ≤ Nn n K := by
      unfold Nn
      calc 1 = n.choose 0 := by simp
        _ ≤ ∑ j ∈ Finset.range (K + 1), n.choose j :=
          Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _) (by simp)
    exact_mod_cast this
  have c5 : (n.choose (K - d) : ℝ) / (2 * (n.choose K : ℝ)) ≤ (Nn n (K - d) : ℝ) / (Nn n K : ℝ) := by
    have hle : n.choose (K - d) ≤ Nn n (K - d) := by
      unfold Nn
      exact Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _)
        (Finset.self_mem_range_succ _)
    apply div_le_div₀ (by positivity) (by exact_mod_cast hle) hNpos
    exact_mod_cast c4
  have c6 : (n.choose (K - d) : ℝ) / (2 * (n.choose K : ℝ)) =
      1 / 2 * ∏ j ∈ Finset.range d, ((K : ℝ) - j) / ((n : ℝ) - K + j + 1) := by
    rw [← choose_ratio n K hKn d (by omega)]
    field_simp
  have hKR : (K : ℝ) ≤ n := by exact_mod_cast hKn
  have c7 : 1 / 2 * ((K : ℝ) / (2 * n)) ^ d ≤
      1 / 2 * ∏ j ∈ Finset.range d, ((K : ℝ) - j) / ((n : ℝ) - K + j + 1) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [show ((K : ℝ) / (2 * n)) ^ d = ∏ _j ∈ Finset.range d, (K : ℝ) / (2 * n) by rw [Finset.prod_const, Finset.card_range]]
    apply Finset.prod_le_prod
    · intro j _; positivity
    · intro j hj
      rw [Finset.mem_range] at hj
      have hj2 : 2 * j + 2 ≤ K := by omega
      have hj2R : (2 * j + 2 : ℝ) ≤ K := by exact_mod_cast hj2
      have hjK : (j : ℝ) + 1 ≤ K := by linarith
      have hden : (0 : ℝ) < (n : ℝ) - K + j + 1 := by
        have : (0 : ℝ) ≤ j := by positivity
        linarith
      rw [div_le_div_iff₀ (by positivity) hden]
      have : (0 : ℝ) ≤ K := by positivity
      nlinarith
  have c8 : 1 / 2 * ((D : ℝ) / (16 * n)) ^ d ≤ 1 / 2 * ((K : ℝ) / (2 * n)) ^ d := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (D : ℝ) ≤ 4 * K + 3 := by exact_mod_cast h4K'
    have : (32 : ℝ) ≤ D := by exact_mod_cast (show 32 ≤ D by omega)
    nlinarith
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, ?_⟩
  -- final estimate
  have hA : 1 / 2 * ((D : ℝ) / (16 * n)) ^ d ≤ (Nn n (K - d) : ℝ) / (Nn n K : ℝ) := by
    linarith
  have hPd : 0 < (p - 1) * d := Nat.mul_pos (by omega) (by omega)
  have ht1 : D ≤ 16 * ((p - 1) * d) * t := by
    have hlt := Nat.lt_mul_div_succ D (show 0 < 8 * (p - 1) * d by positivity)
    rw [← ht] at hlt
    have ht1' : 1 ≤ t := by
      rw [ht, Nat.le_div_iff_mul_le (by positivity)]; linarith
    have : 8 * (p - 1) * d * (t + 1) ≤ 16 * ((p - 1) * d) * t := by
      have : 8 * (p - 1) * d * (t + 1) = 8 * ((p - 1) * d) * t + 8 * ((p - 1) * d) := by ring
      rw [this]
      have : 8 * ((p - 1) * d) ≤ 8 * ((p - 1) * d) * t := Nat.le_mul_of_pos_right _ ht1'
      linarith
    omega
  have hPR : (((p - 1 : ℕ)) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have ht1R : (D : ℝ) ≤ 16 * (((p : ℝ) - 1) * d) * t := by
    have := (show ((D : ℕ) : ℝ) ≤ ((16 * ((p - 1) * d) * t : ℕ) : ℝ) by exact_mod_cast ht1)
    push_cast at this; rw [hPR] at this; exact this
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  set X := ((D : ℝ) / (16 * n)) ^ d with hX
  have hX0 : 0 ≤ X := by positivity
  unfold eta
  set A := (Nn n (K - d) : ℝ) / (Nn n K : ℝ)
  have hcoef : (1 - 1 / (p : ℝ)) = ((p : ℝ) - 1) / p := by field_simp
  rw [hcoef]
  -- target: D/(32 p d) * X ≤ (p-1)/p * A * t
  have key : (D : ℝ) / (32 * p * d) * X ≤ ((p : ℝ) - 1) / p * (1 / 2 * X) * t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h0 : 0 ≤ (p : ℝ) - 1 := by linarith
    have : ((p : ℝ) - 1) / p * (1 / 2 * X) * t * (32 * p * d) = 16 * (((p : ℝ) - 1) * d) * t * X := by
      field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right ht1R hX0
  refine le_trans key ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left hA
  have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  positivity
