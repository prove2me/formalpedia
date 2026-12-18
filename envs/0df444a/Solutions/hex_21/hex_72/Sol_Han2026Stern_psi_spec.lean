-- Prove2me | solution 1 for Han2026Stern.psi_spec
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:04:18.071037+00:00
-- url     : https://prove2.me/submissions/c72a52ff-01ff-4e20-bb4f-a4be39f5e279

import Theorems.hex_28.hex_a3.Thm_Han2026Stern_stern_rec

open Han2026Stern PowerSeries

private theorem rho_coeff (F : PowerSeries ℤ) (n : ℕ) :
    coeff n ((1 + X + X ^ 2) * F) = coeff n F +
      (if 1 ≤ n then coeff (n - 1) F else 0) + (if 2 ≤ n then coeff (n - 2) F else 0) := by
  rw [add_mul, add_mul, one_mul, map_add, map_add, coeff_X_pow_mul',
    ← pow_one (X : PowerSeries ℤ), coeff_X_pow_mul']

private theorem inverse_eq :
    (1 + X + X ^ 2) * invOfUnit G 1 = expand 2 (by decide) (invOfUnit G 1) := by
  have hg : G = (1 + X + X ^ 2) * expand 2 (by decide) G := by
    ext n
    rw [rho_coeff]
    simp only [coeff_expand, G, coeff_mk]
    rcases n with _ | _ | n
    · norm_num
    · norm_num [stern_rec.2.2 1 le_rfl |>.1]
    · have he := stern_rec.2.2 (n / 2 + 1) (by omega)
      have ho := stern_rec.2.2 (n / 2 + 2) (by omega)
      split_ifs <;> try omega
      all_goals
        simp only [add_zero, zero_add]
        first
        | rw [add_comm (stern _)]
          convert he.2 using 1 <;> congr 2 <;> omega
        | convert ho.1 using 1 <;> congr 1 <;> omega
  have h := mul_invOfUnit G 1 (by exact stern_rec.2.1)
  have hex := congrArg (expand 2 (by decide) (R := ℤ)) h
  rw [map_mul, map_one] at hex
  calc
    _ = (1 + X + X ^ 2) * invOfUnit G 1 *
        (expand 2 (by decide) G * expand 2 (by decide) (invOfUnit G 1)) := by rw [hex, mul_one]
    _ = ((1 + X + X ^ 2) * expand 2 (by decide) G * invOfUnit G 1) *
        expand 2 (by decide) (invOfUnit G 1) := by ring
    _ = _ := by rw [← hg, h, one_mul]

theorem solution :
    PowerSeries.invOfUnit G 1 =
      1 - PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 * PowerSeries.mk psi := by
  let H := invOfUnit G 1 - (1 - X - X ^ 2)
  have h0 : coeff 0 H = 0 := by simp [H]
  have h : (1 + X + X ^ 2) * H = expand 2 (by decide) H + (X ^ 3 + X ^ 3) := by
    dsimp [H]
    rw [mul_sub, inverse_eq, map_sub, map_sub, map_sub, map_pow, map_one, expand_X]
    ring
  have recH (n : ℕ) := congrArg (coeff n) h
  simp only [rho_coeff, map_add, coeff_expand, coeff_X_pow] at recH
  have h1 := recH 1
  have h2 := recH 2
  norm_num [h0] at h1 h2
  have hev (n : ℕ) : 2 ∣ coeff n H := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn, h0]
      have hprev := ih (n - 1) (by omega)
      have hprev' := ih (n - 2) (by omega)
      have hhalf := ih (n / 2) (by omega)
      specialize recH n
      split_ifs at recH <;> omega
  rw [mul_assoc, ← sub_eq_iff_eq_add', two_mul]
  change H = _
  ext n
  simp only [map_add, coeff_X_pow_mul', coeff_mk]
  split_ifs with h3
  · have hh : coeff n H = coeff n (invOfUnit G 1) := by
      simp [H, coeff_one, coeff_X, coeff_X_pow, show n ≠ 0 by omega,
        show n ≠ 1 by omega, show n ≠ 2 by omega]
    unfold psi
    rw [Nat.sub_add_cancel h3, ← hh]
    have := hev n
    omega
  · interval_cases n <;> omega
