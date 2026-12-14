-- Prove2me | solution 1 for DQIShattered.eq_3_29_3_31
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:33:17.797709+00:00
-- url     : https://prove2.me/submissions/98de7d8e-48fe-4c7e-9e75-6f2948a9a8d3

import Mathlib
import Definitions.hex_df.hex_6a.Def_DQIShattered_Thresholds

open DQIShattered

/-- For nonnegative reals, a strict inequality is equivalent to the strict inequality between the
squares. -/
private lemma dqi10_lt_iff_sq_lt_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ a ^ 2 < b ^ 2 :=
  (pow_lt_pow_iff_left₀ ha hb two_ne_zero).symm

/-- `K_*(k) ≥ 0`: a supremum of positive reals is nonnegative (this also covers an empty or
unbounded set, where the real `sSup` is `0`). -/
private lemma dqi10_Kstar_nonneg (k : ℕ) : 0 ≤ Kstar k := by
  unfold Kstar
  exact Real.sSup_nonneg fun d hd => hd.1.le

/-- `K_*(k) ≤ k`: every `d` in the defining set satisfies `e^{-d} = Φ_{d,k}(1) ≤ 1 - d/k`,
which forces `d < k`. -/
private lemma dqi10_Kstar_le (k : ℕ) (hk : 3 ≤ k) : Kstar k ≤ (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by
    have hk' : 0 < k := by omega
    exact_mod_cast hk'
  have hub : ∀ d ∈ {d : ℝ | 0 < d ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, Phi d k x ≤ 1 - d / k},
      d ≤ (k : ℝ) := by
    rintro d ⟨_, hd⟩
    have h1 : Phi d k 1 ≤ 1 - d / k := hd 1 ⟨zero_le_one, le_refl 1⟩
    have hPhi : Phi d k 1 = Real.exp (-d) := by
      unfold Phi
      simp only [one_pow, mul_one]
      field_simp
      ring
    rw [hPhi] at h1
    have hexp : 0 < Real.exp (-d) := Real.exp_pos _
    have h2 : d / k < 1 := by linarith
    rw [div_lt_one hk0] at h2
    exact h2.le
  unfold Kstar
  exact Real.sSup_le hub hk0.le

/-- (3.29)–(3.30) for an abstract ratio `c ∈ [0, 1]`. -/
private lemma dqi10_part1 (c γ : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) :
    2 * Real.sqrt (γ * (1 - γ)) < c ↔ γ < 1 / 2 - 1 / 2 * Real.sqrt (1 - c ^ 2) := by
  have hs0 : 0 ≤ Real.sqrt (1 - c ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have ht0 : 0 ≤ Real.sqrt (γ * (1 - γ)) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (γ * (1 - γ)) ^ 2 = γ * (1 - γ) :=
    Real.sq_sqrt (mul_nonneg hγ0 (by linarith))
  have hexp : (1 - 2 * γ) ^ 2 = 1 - 2 ^ 2 * (γ * (1 - γ)) := by ring
  calc 2 * Real.sqrt (γ * (1 - γ)) < c
      ↔ (2 * Real.sqrt (γ * (1 - γ))) ^ 2 < c ^ 2 :=
        dqi10_lt_iff_sq_lt_sq (mul_nonneg zero_le_two ht0) hc0
    _ ↔ Real.sqrt (1 - c ^ 2) ^ 2 < (1 - 2 * γ) ^ 2 := by
        rw [mul_pow, ht2, hs2, hexp]
        constructor <;> intro h <;> linarith
    _ ↔ Real.sqrt (1 - c ^ 2) < 1 - 2 * γ := (dqi10_lt_iff_sq_lt_sq hs0 (by linarith)).symm
    _ ↔ γ < 1 / 2 - 1 / 2 * Real.sqrt (1 - c ^ 2) := by
        constructor <;> intro h <;> linarith

/-- (3.31) for an abstract ratio `c ∈ [0, 1]`. -/
private lemma dqi10_part2 (c β : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hβ : 0 ≤ β) :
    1 / 2 - 1 / (2 * Real.cosh β) < 1 / 2 - 1 / 2 * Real.sqrt (1 - c ^ 2) ↔ Real.tanh β < c := by
  have hs0 : 0 ≤ Real.sqrt (1 - c ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hch : 0 < Real.cosh β := Real.cosh_pos β
  have hch' : 0 ≤ 1 / Real.cosh β := (one_div_pos.mpr hch).le
  have hth0 : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hβ) hch.le
  have hth2 : Real.tanh β ^ 2 = 1 - (1 / Real.cosh β) ^ 2 := by
    have hcs : Real.cosh β ^ 2 = Real.sinh β ^ 2 + 1 := Real.cosh_sq β
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_pow, one_pow, eq_sub_iff_add_eq, ← add_div,
      ← hcs]
    exact div_self (pow_ne_zero 2 hch.ne')
  have e : 1 / (2 * Real.cosh β) = 1 / 2 * (1 / Real.cosh β) := by
    rw [one_div_mul_one_div]
  calc 1 / 2 - 1 / (2 * Real.cosh β) < 1 / 2 - 1 / 2 * Real.sqrt (1 - c ^ 2)
      ↔ Real.sqrt (1 - c ^ 2) < 1 / Real.cosh β := by
        rw [e]
        constructor <;> intro h <;> linarith
    _ ↔ Real.sqrt (1 - c ^ 2) ^ 2 < (1 / Real.cosh β) ^ 2 := dqi10_lt_iff_sq_lt_sq hs0 hch'
    _ ↔ Real.tanh β ^ 2 < c ^ 2 := by
        rw [hs2, hth2]
        constructor <;> intro h <;> linarith
    _ ↔ Real.tanh β < c := (dqi10_lt_iff_sq_lt_sq hth0 hc0).symm

theorem solution (k : ℕ) (hk : 3 ≤ k) (D : ℝ) (hD : (k : ℝ) ≤ D) :
    (∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / 2 → (erasureRate γ < Kstar k / D ↔ γ < gammaUSD k D)) ∧
    ∀ β : ℝ, 0 ≤ β → (gammaOf β < gammaUSD k D ↔ Real.tanh β < Kstar k / D) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by
    have hk' : 0 < k := by omega
    exact_mod_cast hk'
  have hD0 : 0 < D := lt_of_lt_of_le hk0 hD
  have hc0 : 0 ≤ Kstar k / D := div_nonneg (dqi10_Kstar_nonneg k) hD0.le
  have hc1 : Kstar k / D ≤ 1 := (div_le_one hD0).mpr ((dqi10_Kstar_le k hk).trans hD)
  constructor
  · intro γ hγ0 hγ1
    unfold erasureRate gammaUSD
    exact dqi10_part1 (Kstar k / D) γ hc0 hc1 hγ0 hγ1
  · intro β hβ
    unfold gammaOf gammaUSD
    exact dqi10_part2 (Kstar k / D) β hc0 hc1 hβ
