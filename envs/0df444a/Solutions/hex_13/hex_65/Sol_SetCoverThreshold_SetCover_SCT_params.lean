-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.params
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:01.0836+00:00
-- url     : https://prove2.me/submissions/66555131-6e9d-4bf7-8367-f455447af4ab

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT.P_PARAM

open SetCoverThreshold.SetCover.SCT

theorem sq_le_two_pow (s : ℕ) (h : 4 ≤ s) : s ^ 2 ≤ 2 ^ s := by
  induction s, h using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    rw [pow_succ 2 s]
    nlinarith

theorem mul_log_le (W b : ℕ) (h16 : 16 ≤ b) (hW : W ^ 2 ≤ b) : W * Nat.log 2 b ≤ b := by
  set L := Nat.log 2 b with hL
  have hb0 : b ≠ 0 := by omega
  have h2L : 2 ^ L ≤ b := Nat.pow_log_le_self 2 hb0
  have hL4 : 4 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hsq : L ^ 2 ≤ 2 ^ L := sq_le_two_pow L hL4
  rcases le_total W L with h | h
  · calc W * L ≤ L * L := Nat.mul_le_mul_right _ h
      _ = L ^ 2 := by ring
      _ ≤ b := hsq.trans h2L
  · calc W * L ≤ W * W := Nat.mul_le_mul_left _ h
      _ = W ^ 2 := by ring
      _ ≤ b := hW

theorem qbound_eq (c n : ℕ) : qbound c n = n ^ (c * (Nat.log 2 (Nat.log 2 n) + 1)) + c := rfl

theorem two_pow_add_le (u c : ℕ) : 2 ^ u + c ≤ 2 ^ (u + c) := by
  have h1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  have h2 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  rw [pow_add]
  nlinarith

theorem K_bound (G Lg kf n a M : ℕ) (hGlt : G < 2 ^ Lg) (hG : G = 32 * (kf + 2))
    (hna : n < 2 ^ (a + 1)) (hM : M ≤ n ^ kf + kf + n + 1) :
    8 * M + 8 < 2 ^ (Lg + (a + 1) * (kf + 1)) := by
  set N := (n + 1) ^ (kf + 1) with hN
  have h1 : n ^ kf ≤ N := by
    calc n ^ kf ≤ (n + 1) ^ kf := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + 1) ^ (kf + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : n + 1 ≤ N := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ (kf + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hN1 : 1 ≤ N := by omega
  have h3 : kf ≤ kf * N := Nat.le_mul_of_pos_right _ hN1
  have e1 : G * N = 32 * (kf * N) + 64 * N := by rw [hG]; ring
  have hK1 : 8 * M + 8 ≤ G * N := by rw [e1]; omega
  have hn1 : N ≤ 2 ^ ((a + 1) * (kf + 1)) := by
    rw [hN, show 2 ^ ((a + 1) * (kf + 1)) = (2 ^ (a + 1)) ^ (kf + 1) from pow_mul _ _ _]
    exact Nat.pow_le_pow_left (by omega) _
  calc 8 * M + 8 ≤ G * N := hK1
    _ ≤ G * 2 ^ ((a + 1) * (kf + 1)) := Nat.mul_le_mul_left _ hn1
    _ < 2 ^ Lg * 2 ^ ((a + 1) * (kf + 1)) :=
      Nat.mul_lt_mul_of_pos_right hGlt (Nat.two_pow_pos _)
    _ = 2 ^ (Lg + (a + 1) * (kf + 1)) := (pow_add _ _ _).symm

theorem key_arith (W1 s ln : ℕ) (hs : W1 ^ 2 + 2 * W1 + 16 ≤ s) :
    W1 * (s + 2 * ln + 2) ≤ 2 ^ s * (ln + 1) := by
  have hs4 : 4 ≤ s := by nlinarith
  have hsq : s ^ 2 ≤ 2 ^ s := sq_le_two_pow s hs4
  have hW1s : W1 + 2 ≤ s := by nlinarith
  have h0 : (W1 + 2) * s ≤ s * s := Nat.mul_le_mul_right s hW1s
  have h0' : 2 * W1 ≤ 2 * s := by omega
  have e0 : (W1 + 2) * s = W1 * s + 2 * s := by ring
  have e0' : W1 * (s + 2) = W1 * s + 2 * W1 := by ring
  have esq : s ^ 2 = s * s := by ring
  have h1 : W1 * (s + 2) ≤ 2 ^ s := by omega
  have h2 : 2 * W1 ≤ 2 ^ s := by
    have : s < 2 ^ s := Nat.lt_two_pow_self
    omega
  have h3 : 2 * W1 * ln ≤ 2 ^ s * ln := Nat.mul_le_mul_right ln h2
  have e1 : W1 * (s + 2 * ln + 2) = W1 * (s + 2) + 2 * W1 * ln := by ring
  have e2 : 2 ^ s * (ln + 1) = 2 ^ s * ln + 2 ^ s := by ring
  omega

theorem b_lower (s n : ℕ) (hn : 2 ≤ n) :
    Nat.log 2 n * (2 ^ s * (Nat.log 2 (Nat.log 2 n) + 1)) ≤
      Nat.log 2 (qbound (2 ^ s) n) := by
  apply Nat.le_log_of_pow_le (by norm_num)
  have h2a : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  rw [qbound_eq, pow_mul]
  exact le_trans (Nat.pow_le_pow_left h2a _) (Nat.le_add_right _ _)

theorem b_upper (s n : ℕ) (hn : 2 ≤ n) :
    Nat.log 2 (qbound (2 ^ s) n) ≤ 2 ^ (s + 2 * Nat.log 2 (Nat.log 2 n) + 2) := by
  rw [qbound_eq]
  have hna : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hal : Nat.log 2 n < 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hlnl : Nat.log 2 (Nat.log 2 n) + 1 ≤ 2 ^ Nat.log 2 (Nat.log 2 n) := Nat.lt_two_pow_self
  generalize Nat.log 2 (Nat.log 2 n) = ln at hal hlnl ⊢
  generalize Nat.log 2 n = a at hna hal
  generalize hS : 2 ^ s = S
  have hS1 : 1 ≤ S := by rw [← hS]; exact Nat.one_le_two_pow
  have he1 : 1 ≤ S * (ln + 1) := by nlinarith
  have hp0 : n ^ (S * (ln + 1)) + S ≠ 0 := by omega
  have hbhi : Nat.log 2 (n ^ (S * (ln + 1)) + S) < (a + 1) * (S * (ln + 1)) + S := by
    apply Nat.log_lt_of_lt_pow hp0
    have h1 : n ^ (S * (ln + 1)) < 2 ^ ((a + 1) * (S * (ln + 1))) := by
      rw [show 2 ^ ((a + 1) * (S * (ln + 1))) = (2 ^ (a + 1)) ^ (S * (ln + 1)) from
        pow_mul _ _ _]
      exact Nat.pow_lt_pow_left hna (Nat.one_le_iff_ne_zero.mp he1)
    calc n ^ (S * (ln + 1)) + S < 2 ^ ((a + 1) * (S * (ln + 1))) + S := by omega
      _ ≤ 2 ^ ((a + 1) * (S * (ln + 1)) + S) := two_pow_add_le _ _
  have ha2 : a + 2 ≤ 2 ^ (ln + 2) := by
    have : 2 ^ (ln + 2) = 2 * 2 ^ (ln + 1) := by ring
    omega
  have hx : (a + 1) * (S * (ln + 1)) + S ≤ S * (a + 2) * (ln + 1) := by
    have e : S * (a + 2) * (ln + 1) = (a + 1) * (S * (ln + 1)) + S * (ln + 1) := by ring
    have : S ≤ S * (ln + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  calc Nat.log 2 (n ^ (S * (ln + 1)) + S) ≤ S * (a + 2) * (ln + 1) := by omega
    _ ≤ S * 2 ^ (ln + 2) * 2 ^ ln := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha2) hlnl
    _ = 2 ^ (s + 2 * ln + 2) := by
      rw [← hS, ← pow_add, ← pow_add, show s + (ln + 2) + ln = s + 2 * ln + 2 by omega]

theorem lam_upper (s n : ℕ) (hn : 2 ≤ n) :
    Nat.log 2 (Nat.log 2 (qbound (2 ^ s) n)) ≤ s + 2 * Nat.log 2 (Nat.log 2 n) + 2 := by
  have := Nat.log_mono_right (b := 2) (b_upper s n hn)
  rwa [Nat.log_pow (by norm_num)] at this

theorem logK_large (kf n M : ℕ) (hn : 2 ≤ n) (hM : M ≤ n ^ kf + kf + n + 1) :
    Nat.log 2 (8 * M + 8) + 1 ≤
      Nat.log 2 n * (Nat.log 2 (32 * (kf + 2)) + 1 + 2 * kf + 2) := by
  have hGlt : 32 * (kf + 2) < 2 ^ (Nat.log 2 (32 * (kf + 2)) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hna : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have ha1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have hKb := K_bound (32 * (kf + 2)) (Nat.log 2 (32 * (kf + 2)) + 1) kf n (Nat.log 2 n) M
    hGlt rfl hna hM
  have := Nat.log_lt_of_lt_pow (by omega) hKb
  generalize Nat.log 2 (32 * (kf + 2)) + 1 = Lg at this ⊢
  generalize Nat.log 2 n = a at this ha1 ⊢
  have e1 : (a + 1) * (kf + 1) = a * kf + a + kf + 1 := by ring
  have e2 : a * (Lg + 2 * kf + 2) = a * Lg + 2 * (a * kf) + 2 * a := by ring
  have h1 : Lg ≤ a * Lg := Nat.le_mul_of_pos_left _ ha1
  have h2 : kf ≤ a * kf := Nat.le_mul_of_pos_left _ ha1
  omega

theorem logK_small (kf n M : ℕ) (hn : n < 2) (hM : M ≤ n ^ kf + kf + n + 1) :
    Nat.log 2 (8 * M + 8) + 1 ≤ Nat.log 2 (32 * (kf + 2)) + 1 + 2 * kf + 2 := by
  have hGlt : 32 * (kf + 2) < 2 ^ (Nat.log 2 (32 * (kf + 2)) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hnk : n ^ kf ≤ 1 := pow_le_one₀ (by omega) (by omega)
  have hKG : 8 * M + 8 ≤ 32 * (kf + 2) := by omega
  have : Nat.log 2 (8 * M + 8) < Nat.log 2 (32 * (kf + 2)) + 1 :=
    Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hKG hGlt)
  omega

/-- The key Nat estimate: `(log₂ K + 1) · A · E · λ_p ≤ log₂ p` with `K = 8M + 8`. -/
theorem core (A E kf s : ℕ)
    (hs : ((Nat.log 2 (32 * (kf + 2)) + 1 + 2 * kf + 2) * A * E) ^ 2 +
      2 * ((Nat.log 2 (32 * (kf + 2)) + 1 + 2 * kf + 2) * A * E) + 16 ≤ s)
    (n M : ℕ) (hM : M ≤ n ^ kf + kf + n + 1) :
    (Nat.log 2 (8 * M + 8) + 1) * A * E * Nat.log 2 (Nat.log 2 (qbound (2 ^ s) n)) ≤
      Nat.log 2 (qbound (2 ^ s) n) := by
  have hbs : s ≤ Nat.log 2 (qbound (2 ^ s) n) := by
    apply Nat.le_log_of_pow_le (by norm_num)
    rw [qbound_eq]; exact Nat.le_add_left _ _
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hl := logK_small kf n M hn hM
    generalize Nat.log 2 (32 * (kf + 2)) + 1 + 2 * kf + 2 = V at hs hl
    generalize Nat.log 2 (qbound (2 ^ s) n) = b at hbs ⊢
    generalize Nat.log 2 (8 * M + 8) + 1 = U at hl ⊢
    have hWW1 : U * A * E ≤ V * A * E :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)
    apply mul_log_le _ b (by omega)
    calc (U * A * E) ^ 2 ≤ (V * A * E) ^ 2 := Nat.pow_le_pow_left hWW1 2
      _ ≤ s := by omega
      _ ≤ b := hbs
  · have hl := logK_large kf n M hn hM
    have hlo := b_lower s n hn
    have hlam := lam_upper s n hn
    generalize Nat.log 2 (32 * (kf + 2)) + 1 + 2 * kf + 2 = V at hs hl
    have hkey := key_arith (V * A * E) s (Nat.log 2 (Nat.log 2 n)) hs
    generalize Nat.log 2 (Nat.log 2 (qbound (2 ^ s) n)) = lam at hlam ⊢
    generalize Nat.log 2 (qbound (2 ^ s) n) = b at hlo ⊢
    generalize Nat.log 2 (Nat.log 2 n) = ln at hlo hlam hkey
    generalize Nat.log 2 n = a at hl hlo
    generalize Nat.log 2 (8 * M + 8) + 1 = U at hl ⊢
    have hWa : U * A * E ≤ a * (V * A * E) := by
      calc U * A * E ≤ a * V * A * E := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)
        _ = a * (V * A * E) := by ring
    calc U * A * E * lam ≤ (a * (V * A * E)) * (s + 2 * ln + 2) := Nat.mul_le_mul hWa hlam
      _ = a * ((V * A * E) * (s + 2 * ln + 2)) := by ring
      _ ≤ a * (2 ^ s * (ln + 1)) := Nat.mul_le_mul_left _ hkey
      _ ≤ b := hlo

theorem mbound (X a m : ℕ) (hX : a + 1 ≤ X) (hm : m ≤ X ^ a + a + X + 1) :
    m ≤ (X + 1) ^ (a + 2) := by
  have h1 : X ^ a ≤ (X + 1) ^ a := Nat.pow_le_pow_left (by omega) _
  have h2 : 1 ≤ X ^ a := Nat.one_le_pow _ _ (by omega)
  generalize X ^ a = Y at h1 h2 hm
  generalize hZ : (X + 1) ^ a = Z at h1
  have e : (X + 1) ^ (a + 2) = Z * (X * X + 2 * X + 1) := by rw [← hZ]; ring
  rw [e]
  have h3 : Y * (X * X + 2 * X + 1) ≤ Z * (X * X + 2 * X + 1) := Nat.mul_le_mul_right _ h1
  have h4 : X * X + 2 * X ≤ Y * (X * X + 2 * X) := Nat.le_mul_of_pos_left _ (by omega)
  have e2 : Y * (X * X + 2 * X + 1) = Y * (X * X + 2 * X) + Y := by ring
  have h5 : X ≤ X * X := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem part_iv (ε cR : ℝ) (hε : 0 < ε) (k lam b T m' Q : ℕ) (Lr : ℝ) (hk : 2 ≤ k)
    (hL : 3 * (lam : ℝ) ≤ cR * Lr) (hb : b < 2 ^ (lam + 1)) (hm : m' < 2 ^ T) (hm1 : 2 ≤ m')
    (hT : 16 * k ^ 4 * T ^ 2 ≤ Q * b ^ 2) (hQ : (Q : ℝ) ≤ ε * b) :
    (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(cR * Lr)) < 2 * (2 * (ε / 8)) / (k * Real.log m') ^ 2 := by
  have hm1r : (1 : ℝ) < m' := by exact_mod_cast hm1
  have hlogpos : 0 < Real.log m' := Real.log_pos hm1r
  have hlogT : Real.log m' < T := by
    have h1 : Real.log m' < Real.log ((2 : ℝ) ^ T) := by
      apply Real.log_lt_log (by positivity)
      exact_mod_cast hm
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hT0 : (0 : ℝ) ≤ T := by positivity
    nlinarith
  set y : ℝ := (2 : ℝ) ^ (-(cR * Lr)) with hy
  set Z : ℝ := (2 : ℝ) ^ (3 * lam) with hZ
  have hy0 : 0 < y := by positivity
  have hZ0 : 0 < Z := by positivity
  have hyZ : Z * y ≤ 1 := by
    have h1 : y ≤ (2 : ℝ) ^ (-(3 * (lam : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg (by norm_num), show (3 * (lam : ℝ)) = ((3 * lam : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast] at h1
    calc Z * y ≤ Z * Z⁻¹ := mul_le_mul_of_nonneg_left h1 hZ0.le
      _ = 1 := mul_inv_cancel₀ hZ0.ne'
  have hb3 : (b : ℝ) ^ 3 < 8 * Z := by
    have : b ^ 3 < 8 * 2 ^ (3 * lam) := by
      calc b ^ 3 < (2 ^ (lam + 1)) ^ 3 := Nat.pow_lt_pow_left hb (by norm_num)
        _ = 8 * 2 ^ (3 * lam) := by ring
    rw [hZ]; exact_mod_cast this
  have hTr : 16 * (k : ℝ) ^ 4 * (T : ℝ) ^ 2 ≤ Q * (b : ℝ) ^ 2 := by exact_mod_cast hT
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have h2 : ((k : ℝ) ^ 2) ^ 2 * (T : ℝ) ^ 2 ≤ ε * (b : ℝ) ^ 3 / 16 := by
    have : (Q : ℝ) * (b : ℝ) ^ 2 ≤ ε * b * (b : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    nlinarith
  have hk0 : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hden : 0 < ((k : ℝ) * Real.log m') ^ 2 := by positivity
  rw [lt_div_iff₀ hden]
  have hsq : (Real.log m') ^ 2 < (T : ℝ) ^ 2 := by
    have := hlogpos.le
    nlinarith
  have hk4 : 0 < ((k : ℝ) ^ 2) ^ 2 := by positivity
  calc (k : ℝ) ^ 2 * y * ((k : ℝ) * Real.log m') ^ 2
      = ((k : ℝ) ^ 2) ^ 2 * (Real.log m') ^ 2 * y := by ring
    _ < ((k : ℝ) ^ 2) ^ 2 * (T : ℝ) ^ 2 * y :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq hk4) hy0
    _ ≤ (ε * (b : ℝ) ^ 3 / 16) * y := mul_le_mul_of_nonneg_right h2 hy0.le
    _ ≤ (ε * (8 * Z) / 16) * y := by
      apply mul_le_mul_of_nonneg_right _ hy0.le
      have := mul_le_mul_of_nonneg_left hb3.le hε.le
      linarith
    _ = (ε / 2) * (Z * y) := by ring
    _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hyZ (by linarith)
    _ = 2 * (2 * (ε / 8)) := by ring

theorem part_v (ε q : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hq1 : (1 - ε / 2) * Real.log 2 < q)
    (W' N E x : ℕ) (hx : x < 2 ^ (W' + N + 1)) (hx0 : 0 < x) (hW : 1 ≤ W') (hWE : W' * E ≤ N)
    (hE : 4 ≤ ε * E) :
    (1 - ε) * Real.log (x : ℝ) < q * (N : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (x : ℝ) < (W' + N + 1 : ℝ) * Real.log 2 := by
    have : Real.log (x : ℝ) < Real.log ((2 : ℝ) ^ (W' + N + 1)) := by
      apply Real.log_lt_log (by exact_mod_cast hx0)
      exact_mod_cast hx
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hWE' : (W' : ℝ) * E ≤ N := by exact_mod_cast hWE
  have hW' : (1 : ℝ) ≤ W' := by exact_mod_cast hW
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have h2 : 2 * (W' : ℝ) ≤ (ε / 2) * N := by
    have := mul_le_mul_of_nonneg_left hWE' hε.le
    nlinarith
  have h3 : (1 - ε) * (W' + N + 1 : ℝ) ≤ (1 - ε / 2) * N := by nlinarith
  have h4 : (1 - ε / 2) * Real.log 2 * N ≤ q * N := mul_le_mul_of_nonneg_right hq1.le hN0
  have h5 : 0 < 1 - ε := by linarith
  calc (1 - ε) * Real.log (x : ℝ) < (1 - ε) * ((W' + N + 1 : ℝ) * Real.log 2) :=
        mul_lt_mul_of_pos_left h1 h5
    _ = ((1 - ε) * (W' + N + 1 : ℝ)) * Real.log 2 := by ring
    _ ≤ ((1 - ε / 2) * N) * Real.log 2 := mul_le_mul_of_nonneg_right h3 hlog2.le
    _ = (1 - ε / 2) * Real.log 2 * N := by ring
    _ ≤ q * N := h4

end SetCoverThreshold.SetCover.SCT.P_PARAM

open SetCoverThreshold.SetCover.SCT.P_PARAM in
theorem SetCoverThreshold.SetCover.SCT.params_pf (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (cR : ℝ) (hcR : 0 < cR) (k t C : ℕ)
    (hk : 2 ≤ k) (hC : 3 ≤ cR * 2 ^ t * C) (q : ℝ) (hq1 : (1 - ε / 2) * Real.log 2 < q)
    (hq2 : q ≤ (1 - ε / 4) * Real.log 2) (aF kf m₀ n₀ : ℕ) :
    ∃ c : ℕ, ∀ n M : ℕ, 1 ≤ M → M ≤ n ^ kf + kf + n + 1 →
      (m₀ ≤ qbound c n ∧ n₀ ≤ qbound c n ∧
        2 ^ ell C t (qbound c n) ≤ (Nat.log 2 (qbound c n)) ^ (2 ^ t * C) ∧
        (8 * M + 8) ^ ell C t (qbound c n) ≤ qbound c n) ∧
      ∀ m' : ℕ, qbound c n ≤ m' →
        m' ≤ (qbound c n + 2 ^ ell C t (qbound c n) + 1) ^ aF + aF +
          (qbound c n + 2 ^ ell C t (qbound c n) + 1) + 1 →
        (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(cR * ell C t (qbound c n))) <
          2 * (2 * (ε / 8)) / (k * Real.log m') ^ 2 ∧
        (1 - ε) * Real.log (((3 * M) ^ ell C t (qbound c n) * m' : ℕ) : ℝ) <
          q * (Nat.log 2 m' : ℝ) := by
  have hC1 : 1 ≤ C := by
    rcases Nat.eq_zero_or_pos C with h | h
    · subst h; norm_num at hC
    · exact h
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = ⌈4 / ε⌉₊ := ⟨_, rfl⟩
  have hE : 4 ≤ ε * E := by
    have h1 : 4 / ε ≤ (E : ℝ) := by rw [hEdef]; exact Nat.le_ceil _
    calc (4 : ℝ) = ε * (4 / ε) := by field_simp
      _ ≤ ε * E := mul_le_mul_of_nonneg_left h1 hε.le
  have hE1 : 1 ≤ E := by
    rcases Nat.eq_zero_or_pos E with h | h
    · rw [h] at hE; norm_num at hE
    · exact h
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ t * C := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact Nat.mul_pos (Nat.two_pow_pos _) hC1
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = (Nat.log 2 (32 * (kf + 2)) + 1 + 2 * kf + 2) * A * E :=
    ⟨_, rfl⟩
  obtain ⟨Qn, hQn⟩ : ∃ Qn : ℕ, Qn = 256 * k ^ 4 * (aF + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = V ^ 2 + 2 * V + 16 + m₀ + n₀ + aF + Qn * E := ⟨_, rfl⟩
  have hs : ((Nat.log 2 (32 * (kf + 2)) + 1 + 2 * kf + 2) * A * E) ^ 2 +
      2 * ((Nat.log 2 (32 * (kf + 2)) + 1 + 2 * kf + 2) * A * E) + 16 ≤ s := by
    rw [← hV]; omega
  refine ⟨2 ^ s, ?_⟩
  intro n M hM1 hM
  have hcore := core A E kf s hs n M hM
  have hPs : 2 ^ s ≤ qbound (2 ^ s) n := by rw [qbound_eq]; exact Nat.le_add_left _ _
  have hL : ∀ p, ell C t p = A * Nat.log 2 (Nat.log 2 p) := fun p => by
    rw [hA]; unfold ell; ring
  simp only [hL]
  rw [← hA]
  generalize qbound (2 ^ s) n = P at hcore hPs ⊢
  have hs2 : s < 2 ^ s := Nat.lt_two_pow_self
  have hs16 : 16 ≤ s := by omega
  have hP0 : P ≠ 0 := by omega
  have hbs : s ≤ Nat.log 2 P := Nat.le_log_of_pow_le (by norm_num) hPs
  have hbP : 2 ^ Nat.log 2 P ≤ P := Nat.pow_log_le_self 2 hP0
  have hPb : P < 2 ^ (Nat.log 2 P + 1) := Nat.lt_pow_succ_log_self (by norm_num) P
  generalize Nat.log 2 P = b at hcore hbs hbP hPb ⊢
  have hb0 : b ≠ 0 := by omega
  have hlb : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 hb0
  have hbl : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have hlam1 : 1 ≤ Nat.log 2 b := Nat.log_pos (by norm_num) (by omega)
  generalize Nat.log 2 b = lam at hcore hlb hbl hlam1 ⊢
  have hU : 8 * M + 8 < 2 ^ (Nat.log 2 (8 * M + 8) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hU1 : 1 ≤ Nat.log 2 (8 * M + 8) + 1 := by omega
  generalize Nat.log 2 (8 * M + 8) + 1 = U at hcore hU hU1
  -- `U · A · ℓ`-type bounds
  have hUAl : U * (A * lam) * E = U * A * E * lam := by ring
  have hUAl1 : U * (A * lam) ≤ b := by
    have : U * (A * lam) * 1 ≤ U * (A * lam) * E := Nat.mul_le_mul_left _ hE1
    omega
  have hiii : (8 * M + 8) ^ (A * lam) ≤ P := by
    calc (8 * M + 8) ^ (A * lam) ≤ (2 ^ U) ^ (A * lam) := Nat.pow_le_pow_left hU.le _
      _ = 2 ^ (U * (A * lam)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hUAl1
      _ ≤ P := hbP
  have h2L : 2 ^ (A * lam) ≤ P :=
    le_trans (Nat.pow_le_pow_left (by omega) _) hiii
  refine ⟨⟨by omega, by omega, ?_, hiii⟩, ?_⟩
  · calc 2 ^ (A * lam) = (2 ^ lam) ^ A := by rw [mul_comm, pow_mul]
      _ ≤ b ^ A := Nat.pow_le_pow_left hlb _
  intro m' hm'1 hm'2
  have hm1 : 2 ≤ m' := by omega
  have hbN : b ≤ Nat.log 2 m' :=
    Nat.le_log_of_pow_le (by norm_num) (le_trans hbP hm'1)
  constructor
  · -- part (iv)
    have hLr : 3 * (lam : ℝ) ≤ cR * ((A * lam : ℕ) : ℝ) := by
      have e : ((A * lam : ℕ) : ℝ) = (2 : ℝ) ^ t * C * lam := by rw [hA]; push_cast; ring
      rw [e]
      have hl0 : (0 : ℝ) ≤ lam := by positivity
      have := mul_le_mul_of_nonneg_right hC hl0
      linarith
    have haF : aF ≤ s := by rw [hsdef]; omega
    have hsP : s ≤ P := le_trans hs2.le hPs
    have hX : aF + 1 ≤ P + 2 ^ (A * lam) + 1 :=
      Nat.add_le_add_right (le_trans haF (le_trans hsP (Nat.le_add_right _ _))) 1
    have hmX := mbound _ aF m' hX hm'2
    have hX2 : P + 2 ^ (A * lam) + 1 + 1 < 2 ^ (b + 3) := by
      have e1 : 2 ^ (b + 3) = 8 * 2 ^ b := by ring
      have e2 : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
      omega
    have hm : m' < 2 ^ ((b + 3) * (aF + 2)) := by
      calc m' ≤ (P + 2 ^ (A * lam) + 1 + 1) ^ (aF + 2) := hmX
        _ < (2 ^ (b + 3)) ^ (aF + 2) := Nat.pow_lt_pow_left hX2 (by omega)
        _ = 2 ^ ((b + 3) * (aF + 2)) := (pow_mul _ _ _).symm
    have hT : 16 * k ^ 4 * ((b + 3) * (aF + 2)) ^ 2 ≤ Qn * b ^ 2 := by
      have hT4 : (b + 3) * (aF + 2) ≤ 4 * b * (aF + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      calc 16 * k ^ 4 * ((b + 3) * (aF + 2)) ^ 2 ≤ 16 * k ^ 4 * (4 * b * (aF + 2)) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT4 2)
        _ = Qn * b ^ 2 := by rw [hQn]; ring
    have hQ : (Qn : ℝ) ≤ ε * b := by
      have hQE : Qn * E ≤ b := by omega
      have hQE' : (Qn : ℝ) * E ≤ b := by exact_mod_cast hQE
      have hQ0 : (0 : ℝ) ≤ Qn := by positivity
      have := mul_le_mul_of_nonneg_left hQE' hε.le
      nlinarith
    exact part_iv ε cR hε k lam b ((b + 3) * (aF + 2)) m' Qn _ hk hLr hbl hm hm1 hT hQ
  · -- part (v)
    have h3M : 3 * M < 2 ^ U := by omega
    have hx : (3 * M) ^ (A * lam) * m' < 2 ^ (U * (A * lam) + Nat.log 2 m' + 1) := by
      have hm' : m' < 2 ^ (Nat.log 2 m' + 1) := Nat.lt_pow_succ_log_self (by norm_num) m'
      calc (3 * M) ^ (A * lam) * m' ≤ 2 ^ (U * (A * lam)) * m' := by
            apply Nat.mul_le_mul_right
            calc (3 * M) ^ (A * lam) ≤ (2 ^ U) ^ (A * lam) := Nat.pow_le_pow_left h3M.le _
              _ = 2 ^ (U * (A * lam)) := (pow_mul _ _ _).symm
        _ < 2 ^ (U * (A * lam)) * 2 ^ (Nat.log 2 m' + 1) :=
            Nat.mul_lt_mul_of_pos_left hm' (Nat.two_pow_pos _)
        _ = 2 ^ (U * (A * lam) + Nat.log 2 m' + 1) := by rw [← pow_add, add_assoc]
    have hx0 : 0 < (3 * M) ^ (A * lam) * m' :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hW : 1 ≤ U * (A * lam) := Nat.mul_pos hU1 (Nat.mul_pos hA1 hlam1)
    have hWE : U * (A * lam) * E ≤ Nat.log 2 m' := by omega
    exact part_v ε q hε hε2 hq1 (U * (A * lam)) (Nat.log 2 m') E _ hx hx0 hW hWE hE


open CookPvsNP SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (cR : ℝ) (hcR : 0 < cR) (k t C : ℕ)
    (hk : 2 ≤ k) (hC : 3 ≤ cR * 2 ^ t * C) (q : ℝ) (hq1 : (1 - ε / 2) * Real.log 2 < q)
    (hq2 : q ≤ (1 - ε / 4) * Real.log 2) (aF kf m₀ n₀ : ℕ) :
    ∃ c : ℕ, ∀ n M : ℕ, 1 ≤ M → M ≤ n ^ kf + kf + n + 1 →
      (m₀ ≤ qbound c n ∧ n₀ ≤ qbound c n ∧
        2 ^ ell C t (qbound c n) ≤ (Nat.log 2 (qbound c n)) ^ (2 ^ t * C) ∧
        (8 * M + 8) ^ ell C t (qbound c n) ≤ qbound c n) ∧
      ∀ m' : ℕ, qbound c n ≤ m' →
        m' ≤ (qbound c n + 2 ^ ell C t (qbound c n) + 1) ^ aF + aF +
          (qbound c n + 2 ^ ell C t (qbound c n) + 1) + 1 →
        (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(cR * ell C t (qbound c n))) <
          2 * (2 * (ε / 8)) / (k * Real.log m') ^ 2 ∧
        (1 - ε) * Real.log (((3 * M) ^ ell C t (qbound c n) * m' : ℕ) : ℝ) <
          q * (Nat.log 2 m' : ℝ) := by
  apply SetCoverThreshold.SetCover.SCT.params_pf <;> assumption
