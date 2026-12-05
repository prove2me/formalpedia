-- Prove2me | solution 1 for RSCapacity.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:59:28.649829+00:00
-- url     : https://prove2.me/submissions/ec298ad7-8cf2-4cc4-bd90-77fd8204e3da

import Mathlib
import Definitions.hex_d3.hex_04.Def_RSCapacity_InterpSpace

set_option autoImplicit false

open RSCapacity

private lemma exists_log_four_bound (s b : ℝ) (hs : 0 < s) (hb : 0 < b)
    (r₀ : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ r₀ ≤ r ∧ 0 < Real.log (Real.exp 1 * r) ∧
      Real.log (Real.exp 1 * r) ^ 4 ≤ b * (r : ℝ) ^ s := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hepow : 0 < (Real.exp 1) ^ s :=
    Real.rpow_pos_of_pos (Real.exp_pos 1) s
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop 4 hs).bound (div_pos hb hepow))

  let r : ℕ := max (max 1 r₀) ⌈x⌉₊
  have hr₁ : 1 ≤ r := (le_max_left 1 r₀).trans (le_max_left _ _)
  have hr₀ : r₀ ≤ r := (le_max_right 1 r₀).trans (le_max_left _ _)
  have hr₁' : (1 : ℝ) ≤ r := by exact_mod_cast hr₁
  have hceil : ⌈x⌉₊ ≤ r := le_max_right _ _
  have hxr : x ≤ (r : ℝ) :=
    (Nat.le_ceil x).trans (by exact_mod_cast hceil)
  have hrer : (r : ℝ) ≤ Real.exp 1 * r :=
    le_mul_of_one_le_left (Nat.cast_nonneg r) he.le
  have hlog : 0 < Real.log (Real.exp 1 * r) :=
    Real.log_pos (he.trans_le
      (le_mul_of_one_le_right (Real.exp_pos 1).le hr₁'))

  have H := hx (Real.exp 1 * r) (hxr.trans hrer)
  change ‖Real.log (Real.exp 1 * r) ^ (4 : ℝ)‖ ≤
    b / (Real.exp 1) ^ s * ‖(Real.exp 1 * r) ^ s‖ at H
  have hp : 0 ≤ (Real.exp 1 * r) ^ s :=
    Real.rpow_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg r)) _
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hlog.le 4),
    Real.norm_of_nonneg hp,
    Real.mul_rpow (Real.exp_pos 1).le (Nat.cast_nonneg r)] at H
  refine ⟨r, hr₁, hr₀, hlog, H.trans ?_⟩
  apply le_of_eq
  field_simp [hepow.ne'] <;> ring

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (L : ℕ) (hL : 1 ≤ L) (r₀ : ℕ) (a : ℝ)
    (ha : 0 < a) :
    ∃ r : ℕ, 1 ≤ r ∧ r₀ ≤ r ∧ ∃ Bγ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∀ k A : ℕ, 1 ≤ k →
      (k : ℝ) ≤ (1 - γ) * n → k + ⌈γ * n⌉₊ ≤ A → A ≤ n →
      (2 ≤ ⌈(1 - γ / 2) * A⌉₊ ∧ ⌈(1 - γ / 2) * A⌉₊ ≤ A ∧ A ≤ n ∧ r₀ ≤ r ∧
        r < ⌈(1 - γ / 2) * A⌉₊ ∧
        1 / (1 - γ / 2) ≤ (A : ℝ) / ((⌈(1 - γ / 2) * A⌉₊ : ℝ) - 1) ∧
        ∀ M : ℕ, M ≤ L * n →
          (M : ℝ) ≤ a * ((⌈(1 - γ / 2) * A⌉₊ : ℝ) - 1) * (r : ℝ) ^ (γ / 2) /
            Real.log (Real.exp 1 * r) ^ 4) ∧
      (γ * n / 2 ≤ (⌈(1 - γ / 2) * A⌉₊ : ℝ) - k ∧ Bdeg (r ^ 3) A ⌈(1 - γ / 2) * A⌉₊ ≤ Bγ) ∧
      ∀ q : ℕ, q.Prime → n ≤ q →
        r < ⌈(1 - γ / 2) * A⌉₊ ∧ ⌈(1 - γ / 2) * A⌉₊ ≤ q ∧
        Bdeg (r ^ 3) A ⌈(1 - γ / 2) * A⌉₊ < q ∧ r ^ 3 * A < q ^ 2 := by
  let s : ℝ := γ / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hhalf : s ≤ (1 : ℝ) / 2 := by dsimp [s]; linarith
  have hfactor : 0 < 1 - s := by linarith only [hhalf]
  have hLpos : 0 < (L : ℝ) := by
    exact_mod_cast (show 0 < L by omega)

  obtain ⟨r, hr₁, hr₀, hlog, hgrowth⟩ :=
    exists_log_four_bound s (a * s / L) hs
      (div_pos (mul_pos ha hs) hLpos) r₀
  let D : ℝ := Real.log (Real.exp 1 * r) ^ 4
  let P : ℝ := (r : ℝ) ^ s
  have hD : 0 < D := pow_pos hlog 4
  have hP : 0 ≤ P := Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hcoef : (L : ℝ) * D ≤ a * s * P := by
    calc
      (L : ℝ) * D ≤ L * (a * s / L * P) :=
        mul_le_mul_of_nonneg_left hgrowth hLpos.le
      _ = a * s * P := by field_simp [hLpos.ne'] <;> ring

  obtain ⟨N, hN⟩ := exists_nat_ge (((r : ℝ) + 1) / s)
  refine ⟨r, hr₁, hr₀, 4 * r ^ 3, 4 * r ^ 3 + 1 + N, ?_⟩
  intro n hn k A hk _hkRate hkA hAn
  let K : ℕ := ⌈(1 - s) * A⌉₊
  have hAn' : (A : ℝ) ≤ n := by exact_mod_cast hAn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hNn : N ≤ n := by omega
  have hNn' : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have hlarge : (r : ℝ) + 1 ≤ (n : ℝ) * s :=
    (div_le_iff₀ hs).mp (hN.trans hNn')

  have hsum : (k : ℝ) + (⌈γ * n⌉₊ : ℝ) ≤ A := by exact_mod_cast hkA
  have hlow : (k : ℝ) + 2 * s * n ≤ A := by
    dsimp [s]
    linarith only [hsum, Nat.le_ceil (γ * (n : ℝ))]
  have hceil : (1 - s) * A ≤ (K : ℝ) := Nat.le_ceil _
  have hupper : (K : ℝ) < (1 - s) * A + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hfactor.le (Nat.cast_nonneg A))
  have hgap : s * n ≤ (K : ℝ) - k := by
    linarith only [hlow, hceil, mul_le_mul_of_nonneg_left hAn' hs.le]
  have hden : s * n ≤ (K : ℝ) - 1 := by
    linarith only [hgap, hk']
  have hrK' : (r : ℝ) < K := by linarith only [hlarge, hden]
  have hrK : r < K := by exact_mod_cast hrK'
  have hK₂ : 2 ≤ K := by omega
  have hK₂' : (2 : ℝ) ≤ K := by exact_mod_cast hK₂
  have hdpos : 0 < (K : ℝ) - 1 := by linarith only [hK₂']
  have hKA : K ≤ A := by
    apply Nat.ceil_le.mpr
    linarith only [mul_nonneg hs.le (Nat.cast_nonneg A : 0 ≤ (A : ℝ))]

  have hAfour : (A : ℝ) ≤ 4 * ((K : ℝ) - 1) := by
    linarith only [hceil, hK₂',
      mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg A)]
  have hB : Bdeg (r ^ 3) A K ≤ 4 * r ^ 3 := by
    unfold Bdeg
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hdpos).mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hAfour
      (pow_nonneg (Nat.cast_nonneg r : 0 ≤ (r : ℝ)) 3)]

  refine ⟨⟨hK₂, hKA, hAn, hr₀, hrK, ?_, ?_⟩, ⟨?_, hB⟩, ?_⟩
  · apply (div_le_div_iff₀ hfactor hdpos).mpr
    linarith only [hupper]
  · intro M hM
    change (M : ℝ) ≤ a * ((K : ℝ) - 1) * P / D
    apply (le_div_iff₀ hD).mpr
    have hM' : (M : ℝ) ≤ (L : ℝ) * n := by exact_mod_cast hM
    linarith only [mul_le_mul_of_nonneg_right hM' hD.le,
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hden (mul_nonneg ha.le hP)]
  · change γ * n / 2 ≤ (K : ℝ) - k
    dsimp [s] at hgap
    linarith only [hgap]
  · intro q _hqPrime hnq
    have hBq : 4 * r ^ 3 < q := by omega
    have hmq : r ^ 3 < q := by omega
    have hqpos : 0 < q := by omega
    refine ⟨hrK, hKA.trans (hAn.trans hnq), hB.trans_lt hBq, ?_⟩
    calc
      r ^ 3 * A ≤ r ^ 3 * q := Nat.mul_le_mul_left _ (hAn.trans hnq)
      _ < q * q := Nat.mul_lt_mul_of_pos_right hmq hqpos
      _ = q ^ 2 := (pow_two q).symm
