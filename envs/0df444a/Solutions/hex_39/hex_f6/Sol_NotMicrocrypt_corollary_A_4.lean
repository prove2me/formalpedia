-- Prove2me | solution 1 for NotMicrocrypt.corollary_A_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:26:44.641126+00:00
-- url     : https://prove2.me/submissions/82c46484-9f74-4fc0-a612-190059fbb022

import Mathlib
import Definitions.hex_fb.hex_ca.Def_NotMicrocrypt_Posterior
import Theorems.hex_24.hex_8d.Thm_NotMicrocrypt_proposition_A_3

open scoped BigOperators Matrix ComplexOrder
open NotMicrocrypt

namespace A4Aux

theorem A0_pos (L : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) : 0 < paramA0 L δ := by
  unfold paramA0
  have h1 : 0 ≤ (L : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have h2 : 0 < Real.log (8 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  linarith

theorem s2_pos (L : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    1 ≤ paramS2 L ε δ := by
  unfold paramS2
  have : 0 < 8 * paramA0 L δ / ε := by have := A0_pos L δ hδ0 hδ1; positivity
  exact Nat.ceil_pos.mpr this

theorem s2_ge (L : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) :
    8 * paramA0 L δ ≤ (paramS2 L ε δ : ℝ) * ε := by
  have h := Nat.le_ceil (8 * paramA0 L δ / ε)
  unfold paramS2
  rw [div_le_iff₀ hε0] at h
  exact h

theorem gamma_pos (L : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    0 < paramGamma L ε δ := by
  unfold paramGamma
  have := s2_pos L ε δ hε0 hδ0 hδ1
  have h : (0 : ℝ) < paramS2 L ε δ := by exact_mod_cast this
  positivity

theorem gamma_lt (L : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    paramGamma L ε δ < 1 := by
  unfold paramGamma
  have := s2_pos L ε δ hε0 hδ0 hδ1
  have h : (1 : ℝ) ≤ paramS2 L ε δ := by exact_mod_cast this
  rw [div_lt_one (by positivity)]
  nlinarith

theorem s1_pos (L : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    1 ≤ paramS1 L ε δ := by
  unfold paramS1
  have := A0_pos L δ hδ0 hδ1
  have := gamma_pos L ε δ hε0 hδ0 hδ1
  exact Nat.ceil_pos.mpr (by positivity)

theorem s1_ge (L : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    2 * paramA0 L δ ≤ (paramS1 L ε δ : ℝ) * paramGamma L ε δ := by
  have h := Nat.le_ceil (2 * paramA0 L δ / paramGamma L ε δ)
  unfold paramS1
  rw [div_le_iff₀ (gamma_pos L ε δ hε0 hδ0 hδ1)] at h
  exact h

theorem zeta_pos (L : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    0 < paramZeta L ε δ := by
  unfold paramZeta
  have := s2_pos L ε δ hε0 hδ0 hδ1
  have h : (0 : ℝ) < paramS2 L ε δ := by exact_mod_cast this
  positivity

theorem zeta_lt (L : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    paramZeta L ε δ < 1 := by
  unfold paramZeta
  have := s2_pos L ε δ hε0 hδ0 hδ1
  have h : (1 : ℝ) ≤ paramS2 L ε δ := by exact_mod_cast this
  rw [div_lt_one (by positivity)]
  nlinarith

theorem sqrt_s2_gamma (L : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    Real.sqrt ((paramS2 L ε δ : ℝ) * paramGamma L ε δ) = δ / 8 := by
  unfold paramGamma
  have := s2_pos L ε δ hε0 hδ0 hδ1
  have h : (0 : ℝ) < paramS2 L ε δ := by exact_mod_cast this
  rw [show (paramS2 L ε δ : ℝ) * (δ ^ 2 / (64 * paramS2 L ε δ)) = (δ / 8) ^ 2 by
    field_simp; ring]
  exact Real.sqrt_sq (by positivity)

theorem s2_zeta (L : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    (paramS2 L ε δ : ℝ) * paramZeta L ε δ = δ / 8 := by
  unfold paramZeta
  have := s2_pos L ε δ hε0 hδ0 hδ1
  have h : (0 : ℝ) < paramS2 L ε δ := by exact_mod_cast this
  field_simp

theorem exp_A0 (L : ℕ) (δ : ℝ) (hδ0 : 0 < δ) :
    Real.exp (-paramA0 L δ) = ((2 : ℝ) ^ L)⁻¹ * (δ / 8) := by
  unfold paramA0
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity),
    Real.exp_nat_mul, Real.exp_log (by norm_num)]
  field_simp

theorem beta_le (L : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (M : ℕ) (hM : M ≤ 2 ^ L) (x : ℝ)
    (hx : paramA0 L δ ≤ x) : (M / 2 : ℝ) * Real.exp (-x) ≤ δ / 16 := by
  have h1 : Real.exp (-x) ≤ Real.exp (-paramA0 L δ) := Real.exp_le_exp.mpr (by linarith)
  rw [exp_A0 L δ hδ0] at h1
  have hM' : (M : ℝ) ≤ 2 ^ L := by exact_mod_cast hM
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  calc (M / 2 : ℝ) * Real.exp (-x) ≤ (2 ^ L / 2 : ℝ) * (((2 : ℝ) ^ L)⁻¹ * (δ / 8)) := by
        apply mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by positivity)
    _ = δ / 16 := by field_simp; ring


theorem logb_ge (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) : 2 ≤ Real.logb 2 (1 / δ) := by
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  calc (2 : ℝ) = Real.logb 2 4 := h4.symm
    _ ≤ Real.logb 2 (1 / δ) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      rw [le_div_iff₀ hδ0]
      linarith

theorem A0_eq (L : ℕ) (δ : ℝ) (hδ0 : 0 < δ) :
    paramA0 L δ = Real.log 2 * ((L : ℝ) + 3 + Real.logb 2 (1 / δ)) := by
  unfold paramA0
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_div (by norm_num) hδ0.ne', h8, Real.logb, one_div, Real.log_inv]
  field_simp
  ring

theorem part2 : ∃ C : ℝ, ∀ (L : ℕ) (ε δ : ℝ), 0 < ε → ε < 1 / 4 → 0 < δ → δ < 1 / 4 →
    ((paramS1 L ε δ + paramS2 L ε δ : ℕ) : ℝ) ≤
      C * ((L : ℝ) + Real.logb 2 (1 / δ)) ^ 2 / (ε * δ ^ 2) := by
  refine ⟨5000, fun L ε δ hε0 hε1 hδ0 hδ1 => ?_⟩
  set B := (L : ℝ) + Real.logb 2 (1 / δ) with hB
  have hB2 : 2 ≤ B := by
    have := logb_ge δ hδ0 hδ1
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  set a := paramA0 L δ with ha_def
  have ha0 : 0 < a := A0_pos L δ hδ0 hδ1
  have ha : a ≤ 2 * B := by
    rw [ha_def, A0_eq L δ hδ0]
    have hl := Real.log_two_lt_d9
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hB' : (L : ℝ) + 3 + Real.logb 2 (1 / δ) = B + 3 := by rw [hB]; ring
    rw [hB']
    nlinarith
  set S2 : ℝ := (paramS2 L ε δ : ℝ) with hS2
  set S1 : ℝ := (paramS1 L ε δ : ℝ) with hS1
  have hS2le : S2 ≤ 8 * a / ε + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * paramA0 L δ / ε by positivity)
    rw [hS2]; unfold paramS2; exact this.le
  have hS2pos : (1 : ℝ) ≤ S2 := by
    rw [hS2]; exact_mod_cast s2_pos L ε δ hε0 hδ0 hδ1
  have hγpos := gamma_pos L ε δ hε0 hδ0 hδ1
  have hS1le : S1 ≤ 2 * a / paramGamma L ε δ + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * paramA0 L δ / paramGamma L ε δ by positivity)
    rw [hS1]; unfold paramS1; exact this.le
  have hγeq : 2 * a / paramGamma L ε δ = 128 * a * S2 / δ ^ 2 := by
    unfold paramGamma
    rw [← hS2]
    have : (0 : ℝ) < S2 := by linarith
    field_simp
    ring
  rw [hγeq] at hS1le
  have h1 : S2 * ε ≤ 8 * a + ε := by
    have := mul_le_mul_of_nonneg_right hS2le hε0.le
    rw [add_mul, div_mul_cancel₀ _ hε0.ne', one_mul] at this
    exact this
  have hD : 0 < ε * δ ^ 2 := by positivity
  have h3 : S1 * (ε * δ ^ 2) ≤ 128 * a * (S2 * ε) + ε * δ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hS1le hD.le
    calc S1 * (ε * δ ^ 2) ≤ (128 * a * S2 / δ ^ 2 + 1) * (ε * δ ^ 2) := this
      _ = 128 * a * (S2 * ε) + ε * δ ^ 2 := by field_simp
  have h4 : 128 * a * (S2 * ε) ≤ 128 * a * (8 * a + ε) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : S2 * (ε * δ ^ 2) ≤ (8 * a + ε) * δ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
    calc S2 * (ε * δ ^ 2) = S2 * ε * δ ^ 2 := by ring
      _ ≤ (8 * a + ε) * δ ^ 2 := this
  have hδ2 : δ ^ 2 ≤ 1 / 16 := by nlinarith
  have h6 : a ^ 2 ≤ 4 * B ^ 2 := by nlinarith
  have h7 : a * ε ≤ B / 2 := by nlinarith
  have h8 : ε * δ ^ 2 ≤ 1 / 64 := by nlinarith
  have h9 : a * δ ^ 2 ≤ B / 8 := by nlinarith
  push_cast
  rw [← hS1, ← hS2, le_div_iff₀ hD]
  nlinarith

end A4Aux

open A4Aux in
theorem solution :
    (∀ {κ X : Type} [Fintype κ] [Fintype X] [DecidableEq X]
      (π : κ → ℝ) (ψ : κ → X → ℂ) (L : ℕ) (ε δ : ℝ)
      (Post1 : (Fin (paramS1 L ε δ) → X) → κ → ℝ)
      (Post2 : (Fin (paramS2 L ε δ) → Bool × Bool × X × X) → κ → ℝ) (τ1 τ2 : ℝ)
      (ρ : κ → Matrix X X ℂ),
      IsDist π → (∀ k, IsUnitVec (ψ k)) → Fintype.card κ ≤ 2 ^ L →
      0 < ε → ε < 1 / 4 → 0 < δ → δ < 1 / 4 →
      IsKernel Post1 → IsKernel Post2 →
      PostErrLE (jointBasis π ψ (paramS1 L ε δ)) Post1 τ1 →
      PostErrLE (jointSelf π ψ (paramS2 L ε δ)) Post2 τ2 →
      τ1 ≤ δ / 8 → τ2 ≤ δ / 8 →
      (∀ a, IsDensity (ρ a) ∧ traceDist (ρ a) (proj (posAmp (ψ a))) ≤ paramZeta L ε δ) →
      ∑ k, ∑ k', postLearnJoint π ψ (paramS1 L ε δ) (paramS2 L ε δ) Post1 ρ Post2 (k, k') *
          (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0) ≤ δ) ∧
    ∃ C : ℝ, ∀ (L : ℕ) (ε δ : ℝ), 0 < ε → ε < 1 / 4 → 0 < δ → δ < 1 / 4 →
      ((paramS1 L ε δ + paramS2 L ε δ : ℕ) : ℝ) ≤
        C * ((L : ℝ) + Real.logb 2 (1 / δ)) ^ 2 / (ε * δ ^ 2) := by
  refine ⟨?_, part2⟩
  intro κ X _ _ _ π ψ L ε δ Post1 Post2 τ1 τ2 ρ hπ hψ hM hε0 hε1 hδ0 hδ1 hP1 hP2 hτ1 hτ2
    hτ1' hτ2' hρ
  have h := (NotMicrocrypt.proposition_A_3 π hπ ψ hψ (paramS1 L ε δ) (paramS2 L ε δ)
    (s1_pos L ε δ hε0 hδ0 hδ1) (s2_pos L ε δ hε0 hδ0 hδ1) ε (paramGamma L ε δ) (paramZeta L ε δ)
    ⟨hε0, by linarith⟩ ⟨gamma_pos L ε δ hε0 hδ0 hδ1, gamma_lt L ε δ hε0 hδ0 hδ1⟩
    ⟨zeta_pos L ε δ hε0 hδ0 hδ1, zeta_lt L ε δ hε0 hδ0 hδ1⟩ Post1 Post2 hP1 hP2 τ1 τ2 hτ1 hτ2
    ρ hρ).1
  have hb2 := beta_le L δ hδ0 (Fintype.card κ) hM ((paramS2 L ε δ : ℝ) * ε / 8)
    (by have := s2_ge L ε δ hε0; linarith)
  have hb1 := beta_le L δ hδ0 (Fintype.card κ) hM ((paramS1 L ε δ : ℝ) * paramGamma L ε δ / 2)
    (by have := s1_ge L ε δ hε0 hδ0 hδ1; linarith)
  rw [sqrt_s2_gamma L ε δ hε0 hδ0 hδ1, s2_zeta L ε δ hε0 hδ0 hδ1] at h
  linarith
