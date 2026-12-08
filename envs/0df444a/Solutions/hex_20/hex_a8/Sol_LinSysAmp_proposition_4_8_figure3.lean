-- Prove2me | solution 1 for LinSysAmp.proposition_4_8_figure3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:24:38.851963+00:00
-- url     : https://prove2.me/submissions/4d0ee979-c689-4244-ba25-10c88b194799

import Mathlib
import Definitions.hex_23.hex_1f.Def_LinSysAmp_figure3
import Theorems.hex_4f.hex_ed.Thm_LinSysAmp_proposition_4_8_attempts
import Theorems.hex_88.hex_6e.Thm_LinSysAmp_proposition_4_8_chebyshev
import Theorems.hex_eb.hex_68.Thm_LinSysAmp_lemma_4_5_accept

set_option autoImplicit false

open Matrix

open LinSysAmp in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (O : Oracle n F) (α δ : ℝ)
    (hα : 0 < α) (hαO : α ≤ lineqSuccess O) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    1 - 64 / (α * (Fintype.card F : ℝ) ^ (2 * k)) ≤
      ((Finset.univ.filter fun M : InvMat n F => ∀ y : Fin n → F,
          1 - δ ≤ (figure3 O k ⌈8 / α * Real.log (1 / δ)⌉₊ M.1 y (some (M.1⁻¹ *ᵥ y))).toReal).card : ℝ) /
        (Fintype.card (InvMat n F) : ℝ) := by
  classical
  have : Nonempty (InvMat n F) := ⟨⟨1, by simp⟩⟩
  have hN : (0 : ℝ) < (Fintype.card (InvMat n F) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hqn : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := pow_pos hq n
  have hacc := lemma_4_5_accept (F := F) hk hkn
  -- the success function is in [0, 1]
  have h0 : ∀ M : InvMat n F, 0 ≤ succFn O M := fun M =>
    mul_nonneg (inv_nonneg.mpr hqn.le) (Finset.sum_nonneg fun c _ => ENNReal.toReal_nonneg)
  have h1 : ∀ M : InvMat n F, succFn O M ≤ 1 := by
    intro M
    unfold succFn
    rw [inv_mul_le_iff₀ hqn, mul_one]
    calc ∑ c : Fin n → F, (O M.1 c (M.1⁻¹ *ᵥ c)).toReal ≤ ∑ c : Fin n → F, (1 : ℝ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h := (O M.1 c).coe_le_one (M.1⁻¹ *ᵥ c)
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
      _ = (Fintype.card F : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
            Fintype.card_fin]
          push_cast
          rfl
  obtain ⟨-, -, hcheb⟩ := proposition_4_8_chebyshev (F := F) hk hkn (succFn O) h0 h1
  set mu : ℝ := (Fintype.card (InvMat n F) : ℝ)⁻¹ * ∑ M, succFn O M with hmu
  have hmuO : mu = lineqSuccess O := by
    rw [hmu]
    unfold lineqSuccess succFn
    rw [← Finset.mul_sum, mul_inv, mul_assoc]
  have hmuα : α ≤ mu := by rw [hmuO]; exact hαO
  have hmu0 : 0 < mu := lt_of_lt_of_le hα hmuα
  have hch := hcheb hmu0
  set g : InvMat n F → ℝ := applyK (Kk n k F) (succFn O) with hg
  set t : ℕ := ⌈8 / α * Real.log (1 / δ)⌉₊ with ht
  -- good matrices succeed
  have hgood : ∀ M : InvMat n F, ¬ g M < mu / 2 → ∀ y : Fin n → F,
      1 - δ ≤ (figure3 O k t M.1 y (some (M.1⁻¹ *ᵥ y))).toReal := by
    intro M hM y
    have hgM : α / 2 ≤ g M := by
      have := not_lt.mp hM
      linarith
    rw [(proposition_4_8_attempts hk hkn O t M y).1]
    have h1' := (proposition_4_8_attempts hk hkn O 1 M y).1
    rw [pow_one] at h1'
    have hx1 : (figure3 O k 1 M.1 y (some (M.1⁻¹ *ᵥ y))).toReal ≤ 1 := by
      have h := (figure3 O k 1 M.1 y).coe_le_one (some (M.1⁻¹ *ᵥ y))
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
    have hx0 : 0 ≤ 1 - (1 - ek n k F) * g M := by
      rw [h1'] at hx1; linarith
    have hx2 : 1 - (1 - ek n k F) * g M ≤ 1 - α / 8 := by
      have : α / 8 ≤ (1 - ek n k F) * g M := by nlinarith
      linarith
    have hpow : (1 - (1 - ek n k F) * g M) ^ t ≤ δ := by
      calc (1 - (1 - ek n k F) * g M) ^ t ≤ (1 - α / 8) ^ t := pow_le_pow_left₀ hx0 hx2 t
        _ ≤ (Real.exp (-(α / 8))) ^ t :=
            pow_le_pow_left₀ (hx0.trans hx2) (Real.one_sub_le_exp_neg _) t
        _ = Real.exp ((t : ℝ) * (-(α / 8))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (Real.log δ) := by
            refine Real.exp_le_exp.mpr ?_
            have hceil : 8 / α * Real.log (1 / δ) ≤ (t : ℝ) := Nat.le_ceil _
            rw [one_div, Real.log_inv] at hceil
            have h3 : -(Real.log δ) ≤ (t : ℝ) * (α / 8) := by
              have h4 := mul_le_mul_of_nonneg_right hceil (by positivity : (0 : ℝ) ≤ α / 8)
              have e : 8 / α * -Real.log δ * (α / 8) = -Real.log δ := by field_simp
              rw [e] at h4
              exact h4
            linarith
        _ = δ := Real.exp_log hδ0
    linarith
  -- counting
  have hsub : (Finset.univ.filter fun M : InvMat n F => ¬ g M < mu / 2) ⊆
      Finset.univ.filter fun M : InvMat n F => ∀ y : Fin n → F,
        1 - δ ≤ (figure3 O k t M.1 y (some (M.1⁻¹ *ᵥ y))).toReal := by
    intro M hM
    rw [Finset.mem_filter] at hM ⊢
    exact ⟨hM.1, hgood M hM.2⟩
  have hcard : ((Finset.univ.filter fun M : InvMat n F => ¬ g M < mu / 2).card : ℝ) ≤
      ((Finset.univ.filter fun M : InvMat n F => ∀ y : Fin n → F,
        1 - δ ≤ (figure3 O k t M.1 y (some (M.1⁻¹ *ᵥ y))).toReal).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsplit : ((Finset.univ.filter fun M : InvMat n F => g M < mu / 2).card : ℝ) +
      ((Finset.univ.filter fun M : InvMat n F => ¬ g M < mu / 2).card : ℝ) =
      (Fintype.card (InvMat n F) : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (InvMat n F)))
      (fun M => g M < mu / 2)).trans Finset.card_univ
  have hbadle : ((Finset.univ.filter fun M : InvMat n F => g M < mu / 2).card : ℝ) /
      (Fintype.card (InvMat n F) : ℝ) ≤ 64 / (α * (Fintype.card F : ℝ) ^ (2 * k)) := by
    have e : ((Finset.univ.filter fun M : InvMat n F => g M < mu / 2).card : ℝ) /
        (Fintype.card (InvMat n F) : ℝ) ≤ 64 * ((Fintype.card F : ℝ) ^ (2 * k))⁻¹ / mu := by
      convert hch using 3
    refine e.trans ?_
    have hQ : (0 : ℝ) < (Fintype.card F : ℝ) ^ (2 * k) := pow_pos hq _
    rw [div_le_div_iff₀ hmu0 (mul_pos hα hQ)]
    have : 64 * ((Fintype.card F : ℝ) ^ (2 * k))⁻¹ * (α * (Fintype.card F : ℝ) ^ (2 * k)) = 64 * α := by
      field_simp
    rw [this]
    linarith
  have hfrac : 1 - ((Finset.univ.filter fun M : InvMat n F => g M < mu / 2).card : ℝ) /
      (Fintype.card (InvMat n F) : ℝ) =
      ((Finset.univ.filter fun M : InvMat n F => ¬ g M < mu / 2).card : ℝ) /
        (Fintype.card (InvMat n F) : ℝ) := by
    have hs2 := hsplit
    rw [add_comm] at hs2
    rw [sub_eq_iff_eq_add, ← add_div, hs2, div_self hN.ne']
  calc 1 - 64 / (α * (Fintype.card F : ℝ) ^ (2 * k))
      ≤ 1 - ((Finset.univ.filter fun M : InvMat n F => g M < mu / 2).card : ℝ) /
          (Fintype.card (InvMat n F) : ℝ) := by linarith
    _ = ((Finset.univ.filter fun M : InvMat n F => ¬ g M < mu / 2).card : ℝ) /
          (Fintype.card (InvMat n F) : ℝ) := hfrac
    _ ≤ _ := div_le_div_of_nonneg_right hcard hN.le
