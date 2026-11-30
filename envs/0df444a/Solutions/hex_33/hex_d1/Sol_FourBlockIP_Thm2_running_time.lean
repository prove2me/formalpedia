-- Prove2me | solution 1 for FourBlockIP.Thm2.running_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:46:53.483055+00:00
-- url     : https://prove2.me/submissions/e0c01069-8c14-4627-bb78-54ae6af93dbc

import Mathlib
import Definitions.hex_a7.hex_67.Def_FourBlockIP_FPT_Framework
import Definitions.hex_b1.hex_98.Def_FourBlockIP_Thm2_FrameworkInstance
namespace FourBlockIP.Thm2Aux.T
theorem log_mul_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow (by positivity)
  calc a * b < 2 ^ (Nat.log 2 a).succ * 2 ^ (Nat.log 2 b).succ :=
        Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self (by norm_num) a)
          (Nat.lt_pow_succ_log_self (by norm_num) b)
    _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 1).succ := by
        rw [← pow_add]; congr 1; omega
theorem log_le_self' (a : ℕ) : Nat.log 2 a ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact (Nat.log_lt_of_lt_pow ha.ne' (Nat.lt_two_pow_self)).le
theorem one_le_log2 (x : ℕ) : 1 ≤ Nat.log 2 (x + 2) := Nat.log_pos (by norm_num) (by omega)
theorem le_two_pow (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le
theorem add_le_mul_pow (x y : ℕ) : x + y ≤ 2 ^ x * 2 ^ y := by
  have h1 : x < 2 ^ x := Nat.lt_two_pow_self
  have h2 : y < 2 ^ y := Nat.lt_two_pow_self
  nlinarith
theorem q5_le (q e : ℕ) (hq : 1 ≤ q) (he : q ≤ e) : q ^ 5 ≤ 3125 * q ^ e := by
  rcases Nat.lt_or_ge q 5 with h | h
  · have : q ^ 5 ≤ 4 ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h1 : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq
    norm_num at this; nlinarith
  · calc q ^ 5 ≤ q ^ e := Nat.pow_le_pow_right hq (by omega)
      _ ≤ 3125 * q ^ e := by omega
theorem pow_add_ge (a y e : ℕ) (hy : 1 ≤ y) (he : 1 ≤ e) : a ^ e + y ≤ (a + y) ^ e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ, pow_succ, mul_add]
  have h1 : a ^ k ≤ (a + y) ^ k := Nat.pow_le_pow_left (by omega) k
  have h2 : 1 ≤ (a + y) ^ k := Nat.one_le_pow _ _ (by omega)
  have h3 : a ^ k * a ≤ (a + y) ^ k * a := Nat.mul_le_mul_right a h1
  nlinarith
theorem succ_pow_le (A B : ℕ) : (A + 1) ^ B ≤ 2 ^ (A * B) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) B
end FourBlockIP.Thm2Aux.T
namespace FourBlockIP.Thm2Aux.T
theorem K_le (c1 rr ss dd s : ℕ) (hrr : 1 ≤ rr) (hss : ss ≤ rr + s) (hdd : 1 ≤ dd) :
    (rr * ss * dd + 1) ^ (c1 * (rr * ss * (rr + s))) ≤
      2 ^ (3125 * c1 * ((rr + s) * dd) ^ (rr * (rr + s))) := by
  refine (succ_pow_le _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  set q := rr + s
  have hq : 1 ≤ q := by omega
  have he : q ≤ rr * q := Nat.le_mul_of_pos_left q (by omega)
  have h1 : rr * ss * dd * (c1 * (rr * ss * q)) ≤ c1 * (q ^ 5 * dd) := by
    have : rr * ss * dd * (c1 * (rr * ss * q)) = c1 * ((rr * ss * rr * ss * q) * dd) := by ring
    rw [this]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    have h2 : rr ≤ q := by omega
    calc rr * ss * rr * ss * q ≤ q * q * q * q * q := by gcongr
      _ = q ^ 5 := by ring
  have h3 : q ^ 5 * dd ≤ 3125 * (q * dd) ^ (rr * q) := by
    rw [mul_pow]
    have h4 := q5_le q (rr * q) hq he
    have h5 : dd ≤ dd ^ (rr * q) := Nat.le_self_pow (by positivity) dd
    calc q ^ 5 * dd ≤ (3125 * q ^ (rr * q)) * dd ^ (rr * q) := Nat.mul_le_mul h4 h5
      _ = _ := by ring
  calc rr * ss * dd * (c1 * (rr * ss * q)) ≤ c1 * (q ^ 5 * dd) := h1
    _ ≤ c1 * (3125 * (q * dd) ^ (rr * q)) := Nat.mul_le_mul_left _ h3
    _ = 3125 * c1 * (q * dd) ^ (rr * q) := by ring
theorem F_le (c1 c2 r s p rr ss dd pp : ℕ) (hrr : 1 ≤ rr) (hr : r ≤ rr) (hss : ss ≤ rr + s)
    (hdd : 1 ≤ dd) (hp : p ≤ pp) :
    (rr * ss * dd + 1) ^ (c1 * (rr * ss * (rr + s))) * (1 + r + s) * (r + s + 3) * (3 * dd + 4)
        + c2 * (r + s + 1) + (r + s + 2 * p) ≤
      (c2 + 2) * 2 ^ ((3125 * c1 + 16) * ((rr + s) * dd) ^ (rr * (rr + s))) * 2 ^ (2 * pp) := by
  set b := (rr + s) * dd with hb
  set e := rr * (rr + s)
  set X := (3125 * c1 + 16) * b ^ e
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hbe : b ≤ b ^ e := Nat.le_self_pow (by positivity) b
  have hrb : r ≤ b := by
    calc r ≤ rr + s := by omega
      _ ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hsb : s ≤ b := by
    calc s ≤ rr + s := by omega
      _ ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hdb : dd ≤ b := Nat.le_mul_of_pos_left _ (by omega)
  have hK := K_le c1 rr ss dd s hrr hss hdd
  have hP : (1 + r + s) * (r + s + 3) * (3 * dd + 4) ≤ 2 ^ (15 * b) := by
    have a1 : 1 + r + s ≤ 2 ^ (2 * b + 1) := le_trans (by omega) (le_two_pow _)
    have a2 : r + s + 3 ≤ 2 ^ (2 * b + 3) := le_trans (by omega) (le_two_pow _)
    have a3 : 3 * dd + 4 ≤ 2 ^ (3 * b + 4) := le_trans (by omega) (le_two_pow _)
    calc (1 + r + s) * (r + s + 3) * (3 * dd + 4) ≤ 2 ^ (2 * b + 1) * 2 ^ (2 * b + 3) * 2 ^ (3 * b + 4) := by
          gcongr
      _ = 2 ^ (7 * b + 8) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (15 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX1 : (rr * ss * dd + 1) ^ (c1 * (rr * ss * (rr + s))) * (1 + r + s) * (r + s + 3) * (3 * dd + 4)
      ≤ 2 ^ X := by
    calc _ = (rr * ss * dd + 1) ^ (c1 * (rr * ss * (rr + s))) * ((1 + r + s) * (r + s + 3) * (3 * dd + 4)) := by ring
      _ ≤ 2 ^ (3125 * c1 * b ^ e) * 2 ^ (15 * b) := Nat.mul_le_mul hK hP
      _ = 2 ^ (3125 * c1 * b ^ e + 15 * b) := by rw [← pow_add]
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by simp only [X]; nlinarith)
  have hX2 : c2 * (r + s + 1) ≤ c2 * 2 ^ X := by
    apply Nat.mul_le_mul_left
    exact le_trans (by omega) ((le_two_pow (r + s + 1)).trans
      (Nat.pow_le_pow_right (by norm_num) (by simp only [X]; nlinarith)))
  have hX3 : r + s + 2 * p ≤ 2 ^ X * 2 ^ (2 * pp) := by
    calc r + s + 2 * p ≤ (r + s) + 2 * pp := by omega
      _ ≤ 2 ^ (r + s) * 2 ^ (2 * pp) := add_le_mul_pow _ _
      _ ≤ 2 ^ X * 2 ^ (2 * pp) := Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) (by simp only [X]; nlinarith))
  have hpp : 1 ≤ 2 ^ (2 * pp) := Nat.one_le_two_pow
  have hX0 : 1 ≤ 2 ^ X := Nat.one_le_two_pow
  calc _ ≤ 2 ^ X + c2 * 2 ^ X + 2 ^ X * 2 ^ (2 * pp) := by omega
    _ ≤ 2 ^ X * 2 ^ (2 * pp) + c2 * (2 ^ X * 2 ^ (2 * pp)) + 2 ^ X * 2 ^ (2 * pp) := by
        gcongr
        · exact Nat.le_mul_of_pos_right _ hpp
        · exact Nat.le_mul_of_pos_right _ hpp
    _ = (c2 + 2) * 2 ^ X * 2 ^ (2 * pp) := by ring
end FourBlockIP.Thm2Aux.T
namespace FourBlockIP.Thm2Aux.T
theorem T_le (K c2 r s t n Δ p width D Tmul : ℕ) (Topt : ℕ → ℕ) (hw : width ≤ D)
    (hT : ∀ σ, Topt σ ≤ K * (max t 1 * max n 1 + r + n * s) *
      Nat.log 2 (max t 1 * max n 1 + r + n * s + 2) * Nat.log 2 (σ + 2))
    (hmul : Tmul ≤ c2 * (r + s + 1) * (max t 1 * max n 1)) :
    Topt ((1 + 2 * (Δ * t * n)) * width) + Tmul + (r + n * s) + (p + p) ≤
      (K * (1 + r + s) * (r + s + 3) * (3 * max Δ 1 + 4) + c2 * (r + s + 1) + (r + s + 2 * p)) *
        (max t 1 * max n 1 * Nat.log 2 (max t 1 * max n 1 + 2) ^ 2 * Nat.log 2 (D + 2)) := by
  set N := max t 1 * max n 1 with hN
  set LN := Nat.log 2 (N + 2)
  set LD := Nat.log 2 (D + 2)
  set dd := max Δ 1
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hLN : 1 ≤ LN := one_le_log2 N
  have hLD : 1 ≤ LD := one_le_log2 D
  have hnN : n ≤ N := (le_max_left n 1).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hU : Δ * t * n ≤ dd * N := by
    have : t * n ≤ N := Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
    calc Δ * t * n = Δ * (t * n) := by ring
      _ ≤ dd * N := Nat.mul_le_mul (le_max_left _ _) this
  have hdd : 1 ≤ dd := le_max_right _ _
  have hNm : N + r + n * s ≤ (1 + r + s) * N := by
    have : n * s ≤ s * N := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hnN
    nlinarith
  have hLNm : Nat.log 2 (N + r + n * s + 2) ≤ (r + s + 3) * LN := by
    have h1 : N + r + n * s + 2 ≤ (1 + r + s) * (N + 2) := by nlinarith
    calc Nat.log 2 (N + r + n * s + 2) ≤ Nat.log 2 ((1 + r + s) * (N + 2)) := Nat.log_mono_right h1
      _ ≤ Nat.log 2 (1 + r + s) + LN + 1 := log_mul_le _ _ (by omega) (by omega)
      _ ≤ (1 + r + s) + LN + 1 := by have := log_le_self' (1 + r + s); omega
      _ ≤ (r + s + 3) * LN := by nlinarith
  have hLσ : Nat.log 2 ((1 + 2 * (Δ * t * n)) * width + 2) ≤ (3 * dd + 4) * LN * LD := by
    have h1 : (1 + 2 * (Δ * t * n)) * width + 2 ≤ (1 + 2 * (Δ * t * n)) * (D + 2) := by
      have := Nat.mul_le_mul_left (1 + 2 * (Δ * t * n)) hw
      rw [mul_add]; omega
    have h2 : 1 + 2 * (Δ * t * n) ≤ (3 * dd) * (N + 2) := by nlinarith
    have h3 : Nat.log 2 (1 + 2 * (Δ * t * n)) ≤ 3 * dd + LN + 1 := by
      calc Nat.log 2 (1 + 2 * (Δ * t * n)) ≤ Nat.log 2 ((3 * dd) * (N + 2)) := Nat.log_mono_right h2
        _ ≤ Nat.log 2 (3 * dd) + LN + 1 := log_mul_le _ _ (by omega) (by omega)
        _ ≤ 3 * dd + LN + 1 := by have := log_le_self' (3 * dd); omega
    calc Nat.log 2 ((1 + 2 * (Δ * t * n)) * width + 2)
        ≤ Nat.log 2 ((1 + 2 * (Δ * t * n)) * (D + 2)) := Nat.log_mono_right h1
      _ ≤ Nat.log 2 (1 + 2 * (Δ * t * n)) + LD + 1 := log_mul_le _ _ (by omega) (by omega)
      _ ≤ 3 * dd + LN + LD + 2 := by omega
      _ ≤ (3 * dd + 4) * LN * LD := by
          have : 1 ≤ LN * LD := Nat.one_le_iff_ne_zero.2 (by positivity)
          have h4 : LN ≤ LN * LD := Nat.le_mul_of_pos_right _ (by omega)
          have h5 : LD ≤ LN * LD := Nat.le_mul_of_pos_left _ (by omega)
          have h6 : 3 * dd ≤ 3 * dd * (LN * LD) := Nat.le_mul_of_pos_right _ (by omega)
          nlinarith
  set W := N * LN ^ 2 * LD with hW
  have hW1 : N ≤ W := by
    have : 1 ≤ LN ^ 2 * LD := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc N = N * 1 := by ring
      _ ≤ N * (LN ^ 2 * LD) := Nat.mul_le_mul_left _ this
      _ = W := by ring
  have hTo : Topt ((1 + 2 * (Δ * t * n)) * width) ≤ K * (1 + r + s) * (r + s + 3) * (3 * dd + 4) * W := by
    calc Topt ((1 + 2 * (Δ * t * n)) * width)
        ≤ K * (N + r + n * s) * Nat.log 2 (N + r + n * s + 2) *
            Nat.log 2 ((1 + 2 * (Δ * t * n)) * width + 2) := hT _
      _ ≤ K * ((1 + r + s) * N) * ((r + s + 3) * LN) * ((3 * dd + 4) * LN * LD) := by gcongr
      _ = K * (1 + r + s) * (r + s + 3) * (3 * dd + 4) * W := by rw [hW]; ring
  have hrest : r + n * s + (p + p) ≤ (r + s + 2 * p) * W := by
    have : n * s ≤ s * N := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hnN
    have h1 : r + n * s + (p + p) ≤ (r + s + 2 * p) * N := by nlinarith
    exact h1.trans (Nat.mul_le_mul_left _ hW1)
  have hmul' : Tmul ≤ c2 * (r + s + 1) * W := hmul.trans (Nat.mul_le_mul_left _ hW1)
  calc _ ≤ K * (1 + r + s) * (r + s + 3) * (3 * dd + 4) * W + c2 * (r + s + 1) * W +
        (r + s + 2 * p) * W := by omega
    _ = _ := by ring
end FourBlockIP.Thm2Aux.T
namespace FourBlockIP.Thm2Aux.T
open FourBlockIP.FPT FourBlockIP.Thm2
theorem width_le (I : Instance) : domainLength (fwl I) (fwu I) ≤ domainLength I.l I.u :=
  Finset.sup_le fun c _ =>
    Finset.le_sup (f := fun j => (I.u j - I.l j).natAbs) (Finset.mem_univ (Sum.inr (colIdx I c)))
theorem glob_le (I : Instance) :
    domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) ≤ domainLength I.l I.u :=
  Finset.sup_le fun j _ =>
    Finset.le_sup (f := fun j => (I.u j - I.l j).natAbs) (Finset.mem_univ (Sum.inl j))
theorem rho_bound (I : Instance) :
    0 ≤ Real.logb 2 (fwRho I + 2) ∧
      Real.logb 2 (fwRho I + 2) ≤ 2 * (Nat.log 2 (domainLength I.l I.u + 2) : ℝ) := by
  set D := domainLength I.l I.u
  set LD := Nat.log 2 (D + 2)
  have hLD : 1 ≤ LD := one_le_log2 D
  have hg : (domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) : ℝ) ≤ D := by
    exact_mod_cast glob_le I
  have hg0 : (0 : ℝ) ≤ domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) := by
    positivity
  have hD : D + 2 < 2 ^ (LD + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hDr : (D : ℝ) + 3 ≤ 2 ^ (LD + 1) := by exact_mod_cast hD
  have hp : (2 : ℝ) ≤ 2 ^ LD := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ LD := pow_le_pow_right₀ (by norm_num) hLD
  have hρ : fwRho I + 2 ≤ (2 : ℝ) ^ (LD + 1) := by
    simp only [fwRho]
    rw [pow_succ] at hDr ⊢
    linarith
  have hρ1 : (1 : ℝ) ≤ fwRho I + 2 := by simp only [fwRho]; linarith
  refine ⟨Real.logb_nonneg (by norm_num) hρ1, ?_⟩
  calc Real.logb 2 (fwRho I + 2) ≤ Real.logb 2 ((2 : ℝ) ^ (LD + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hρ
    _ = (LD + 1 : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; simp
    _ ≤ 2 * (LD : ℝ) := by push_cast; have : (1 : ℝ) ≤ LD := by exact_mod_cast hLD
                           linarith
end FourBlockIP.Thm2Aux.T
namespace FourBlockIP.Thm2Aux.T
theorem expo_le (c c0 c1 c' q dd e pp Lpp : ℕ) (he : 1 ≤ e) (hpp : 1 ≤ pp) (hL : 1 ≤ Lpp)
    (hc' : c0 + (3125 * c1 + 16) ≤ c') (hc2 : c + 2 ≤ c') :
    (c0 * q * dd) ^ e * pp + (3125 * c1 + 16) * (q * dd) ^ e + 2 * pp + c * pp ^ 2 * Lpp ≤
      (c' * q * dd) ^ e * pp + c' * pp ^ 2 * Lpp := by
  have h1 : c0 ^ e + (3125 * c1 + 16) ≤ c' ^ e :=
    (pow_add_ge c0 _ e (by omega) he).trans (Nat.pow_le_pow_left hc' e)
  have hA : (c0 * q * dd) ^ e = c0 ^ e * (q * dd) ^ e := by rw [mul_assoc, mul_pow]
  have hB : (c' * q * dd) ^ e = c' ^ e * (q * dd) ^ e := by rw [mul_assoc, mul_pow]
  rw [hA, hB]
  set W := (q * dd) ^ e
  have h2 : (c0 ^ e + (3125 * c1 + 16)) * W * pp ≤ c' ^ e * W * pp := by gcongr
  have h3 : (3125 * c1 + 16) * W ≤ (3125 * c1 + 16) * W * pp := Nat.le_mul_of_pos_right _ hpp
  have h4 : pp ≤ pp ^ 2 * Lpp := by
    calc pp = pp * 1 * 1 := by ring
      _ ≤ pp * pp * Lpp := by gcongr
      _ = pp ^ 2 * Lpp := by ring
  have h5 : (c + 2) * pp ^ 2 * Lpp ≤ c' * pp ^ 2 * Lpp := by gcongr
  nlinarith [h2, h3, h4, h5]
theorem G_le (c c0 c1 c2 c' p pp q dd e M LD N LN T Lp Lpp : ℕ)
    (hp : p ≤ pp) (hpp : 1 ≤ pp) (he : 1 ≤ e) (hLD : 1 ≤ LD) (hLN : 1 ≤ LN) (hN : 1 ≤ N)
    (hLpp : 1 ≤ Lpp) (hLp : Lp ≤ Lpp)
    (hc' : c0 + (3125 * c1 + 16) ≤ c') (hc2 : c + 2 ≤ c') (hcoef : c * (2 ^ c + 2) * (c2 + 2) ≤ c')
    (hM : M ≤ 2 ^ ((c0 * q * dd) ^ e))
    (hT : T ≤ (c2 + 2) * 2 ^ ((3125 * c1 + 16) * (q * dd) ^ e) * 2 ^ (2 * pp) * (N * LN ^ 2 * LD)) :
    c * M ^ p * 2 ^ (c * p ^ 2 * Lp) * ((2 * LD) ^ c + 2 * LD * T) ≤
      2 ^ ((c' * q * dd) ^ e * pp + c' * pp ^ 2 * Lpp) * c' * N * LN ^ c' * LD ^ c' := by
  set Q := (c0 * q * dd) ^ e
  set X := (3125 * c1 + 16) * (q * dd) ^ e
  have hMp : M ^ p ≤ 2 ^ (Q * pp) := by
    calc M ^ p ≤ (2 ^ Q) ^ p := Nat.pow_le_pow_left hM p
      _ = 2 ^ (Q * p) := by rw [← pow_mul]
      _ ≤ 2 ^ (Q * pp) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hp)
  have h2 : 2 ^ (c * p ^ 2 * Lp) ≤ 2 ^ (c * pp ^ 2 * Lpp) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  set Z := (c2 + 2) * 2 ^ X * 2 ^ (2 * pp) * N * LN ^ 2
  have hZ : 1 ≤ Z := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hT' : T ≤ Z * LD := by
    calc T ≤ _ := hT
      _ = Z * LD := by simp only [Z]; ring
  have hc : LD ^ c ≤ LD ^ (c + 2) := Nat.pow_le_pow_right hLD (by omega)
  have hsq : LD ^ 2 ≤ LD ^ (c + 2) := Nat.pow_le_pow_right hLD (by omega)
  have hS : (2 * LD) ^ c + 2 * LD * T ≤ (2 ^ c + 2) * Z * LD ^ (c + 2) := by
    have e1 : (2 * LD) ^ c ≤ 2 ^ c * Z * LD ^ (c + 2) := by
      rw [mul_pow, mul_assoc]
      apply Nat.mul_le_mul_left
      calc LD ^ c = 1 * LD ^ c := by ring
        _ ≤ Z * LD ^ (c + 2) := Nat.mul_le_mul hZ hc
    have e2 : 2 * LD * T ≤ 2 * Z * LD ^ (c + 2) := by
      calc 2 * LD * T ≤ 2 * LD * (Z * LD) := Nat.mul_le_mul_left _ hT'
        _ = 2 * Z * LD ^ 2 := by ring
        _ ≤ 2 * Z * LD ^ (c + 2) := Nat.mul_le_mul_left _ hsq
    calc (2 * LD) ^ c + 2 * LD * T ≤ 2 ^ c * Z * LD ^ (c + 2) + 2 * Z * LD ^ (c + 2) :=
          Nat.add_le_add e1 e2
      _ = (2 ^ c + 2) * Z * LD ^ (c + 2) := by ring
  have hE := expo_le c c0 c1 c' q dd e pp Lpp he hpp hLpp hc' hc2
  have hLNc : LN ^ 2 ≤ LN ^ c' := Nat.pow_le_pow_right hLN (by omega)
  have hLDc : LD ^ (c + 2) ≤ LD ^ c' := Nat.pow_le_pow_right hLD (by omega)
  calc c * M ^ p * 2 ^ (c * p ^ 2 * Lp) * ((2 * LD) ^ c + 2 * LD * T)
      ≤ c * 2 ^ (Q * pp) * 2 ^ (c * pp ^ 2 * Lpp) * ((2 ^ c + 2) * Z * LD ^ (c + 2)) := by
        gcongr
    _ = (c * (2 ^ c + 2) * (c2 + 2)) * 2 ^ (Q * pp + X + 2 * pp + c * pp ^ 2 * Lpp) * N *
          LN ^ 2 * LD ^ (c + 2) := by
        simp only [Z]; rw [pow_add, pow_add, pow_add]; ring
    _ ≤ c' * 2 ^ ((c' * q * dd) ^ e * pp + c' * pp ^ 2 * Lpp) * N * LN ^ c' * LD ^ c' := by
        gcongr
        · norm_num
    _ = _ := by ring
end FourBlockIP.Thm2Aux.T
namespace FourBlockIP.Thm2Aux.T
open FourBlockIP.FPT FourBlockIP.Thm2
theorem running_time (c c0 c1 c2 : ℕ) : ∃ c' : ℕ, 2 ≤ c' ∧ ∀ (I : Instance) (M Tmul : ℕ) (Topt : ℕ → ℕ),
    1 ≤ M → M ≤ 2 ^ ((c0 * (max I.r 1 + I.s) * max I.delta 1) ^ (max I.r 1 * (max I.r 1 + I.s))) →
    (∀ σ, Topt σ ≤ (max I.r 1 * max I.s 1 * max I.delta 1 + 1) ^ (c1 * (max I.r 1 * max I.s 1 * (max I.r 1 + I.s))) * (max I.t 1 * max I.n 1 + I.r + I.n * I.s) * Nat.log 2 (max I.t 1 * max I.n 1 + I.r + I.n * I.s + 2) * Nat.log 2 (σ + 2)) →
    Tmul ≤ c2 * (I.r + I.s + 1) * (max I.t 1 * max I.n 1) →
    frameworkBound c I.p M (I.delta * I.t * I.n) Topt Tmul (I.r + I.n * I.s) (I.p + I.p) (domainLength (fwl I) (fwu I)) (fwRho I) ≤ (goalBound c' I : ℝ) := by
  refine ⟨c * (2 ^ c + 2) * (c2 + 2) + c0 + 3125 * c1 + 16 + c + 2, by omega, ?_⟩
  intro I M Tmul Topt _hM1 hM hT hmul
  set c' := c * (2 ^ c + 2) * (c2 + 2) + c0 + 3125 * c1 + 16 + c + 2 with hc'
  set rr := max I.r 1
  set ss := max I.s 1
  set dd := max I.delta 1
  set pp := max I.p 1
  set N := max I.t 1 * max I.n 1
  set D := domainLength I.l I.u
  set LD := Nat.log 2 (D + 2)
  set LN := Nat.log 2 (N + 2)
  set T := Topt ((1 + 2 * (I.delta * I.t * I.n)) * domainLength (fwl I) (fwu I)) + Tmul +
    (I.r + I.n * I.s) + (I.p + I.p)
  have hT1 := T_le _ c2 I.r I.s I.t I.n I.delta I.p _ D Tmul Topt (width_le I) hT hmul
  have hF := F_le c1 c2 I.r I.s I.p rr ss dd pp (le_max_right _ _) (le_max_left _ _)
    (by simp only [ss, rr]; omega) (le_max_right _ _) (le_max_left _ _)
  have hTT : T ≤ (c2 + 2) * 2 ^ ((3125 * c1 + 16) * ((rr + I.s) * dd) ^ (rr * (rr + I.s))) *
      2 ^ (2 * pp) * (N * LN ^ 2 * LD) :=
    hT1.trans (Nat.mul_le_mul_right _ hF)
  obtain ⟨hρ0, hρ1⟩ := rho_bound I
  set L := Real.logb 2 (fwRho I + 2)
  have hreal : frameworkBound c I.p M (I.delta * I.t * I.n) Topt Tmul (I.r + I.n * I.s) (I.p + I.p)
      (domainLength (fwl I) (fwu I)) (fwRho I) ≤
      ((c * M ^ I.p * 2 ^ (c * I.p ^ 2 * Nat.log 2 (I.p + 2)) * ((2 * LD) ^ c + 2 * LD * T) : ℕ) : ℝ) := by
    have hTr : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
    have e1 : L ^ c ≤ (2 * (LD : ℝ)) ^ c := pow_le_pow_left₀ hρ0 hρ1 c
    have e2 : L * (T : ℝ) ≤ 2 * (LD : ℝ) * T := mul_le_mul_of_nonneg_right hρ1 hTr
    calc frameworkBound c I.p M (I.delta * I.t * I.n) Topt Tmul (I.r + I.n * I.s) (I.p + I.p)
          (domainLength (fwl I) (fwu I)) (fwRho I)
        = (c : ℝ) * (M : ℝ) ^ I.p * (2 : ℝ) ^ (c * I.p ^ 2 * Nat.log 2 (I.p + 2)) *
            (L ^ c + L * (T : ℝ)) := rfl
      _ ≤ (c : ℝ) * (M : ℝ) ^ I.p * (2 : ℝ) ^ (c * I.p ^ 2 * Nat.log 2 (I.p + 2)) *
            ((2 * (LD : ℝ)) ^ c + 2 * (LD : ℝ) * T) :=
          mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity)
      _ = _ := by push_cast; ring
  refine hreal.trans ?_
  have hG := G_le c c0 c1 c2 c' I.p pp (rr + I.s) dd (rr * (rr + I.s)) M LD N LN T
    (Nat.log 2 (I.p + 2)) (Nat.log 2 (pp + 2)) (le_max_left _ _) (le_max_right _ _)
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) (one_le_log2 _) (one_le_log2 _)
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) (one_le_log2 _)
    (Nat.log_mono_right (by omega)) (by omega) (by omega) (by omega) hM hTT
  exact_mod_cast hG
end FourBlockIP.Thm2Aux.T
open FourBlockIP.FPT FourBlockIP.Thm2 in
theorem solution (c c0 c1 c2 : ℕ) : ∃ c' : ℕ, 2 ≤ c' ∧ ∀ (I : Instance) (M Tmul : ℕ) (Topt : ℕ → ℕ),
    1 ≤ M → M ≤ 2 ^ ((c0 * (max I.r 1 + I.s) * max I.delta 1) ^ (max I.r 1 * (max I.r 1 + I.s))) →
    (∀ σ, Topt σ ≤ (max I.r 1 * max I.s 1 * max I.delta 1 + 1) ^ (c1 * (max I.r 1 * max I.s 1 * (max I.r 1 + I.s))) * (max I.t 1 * max I.n 1 + I.r + I.n * I.s) * Nat.log 2 (max I.t 1 * max I.n 1 + I.r + I.n * I.s + 2) * Nat.log 2 (σ + 2)) →
    Tmul ≤ c2 * (I.r + I.s + 1) * (max I.t 1 * max I.n 1) →
    frameworkBound c I.p M (I.delta * I.t * I.n) Topt Tmul (I.r + I.n * I.s) (I.p + I.p) (domainLength (fwl I) (fwu I)) (fwRho I) ≤ (goalBound c' I : ℝ) :=
  FourBlockIP.Thm2Aux.T.running_time c c0 c1 c2
