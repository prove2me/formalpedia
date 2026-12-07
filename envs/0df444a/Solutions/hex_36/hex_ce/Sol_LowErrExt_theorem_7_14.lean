-- Prove2me | solution 1 for LowErrExt.theorem_7_14
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:08:47.941756+00:00
-- url     : https://prove2.me/submissions/226b1983-fee7-4b84-a8b3-f6cbd68fae1e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_43.hex_0d.Def_LowErrExt_H2
import Definitions.hex_6b.hex_e6.Def_LowErrExt_IsSpread
import Definitions.hex_e3.hex_17.Def_LowErrExt_ipC
import Definitions.hex_4b.hex_75.Def_LowErrExt_strongBias
import Theorems.hex_78.hex_c7.Thm_LowErrExt_corollary_6_34
import Theorems.hex_65.hex_0a.Thm_LowErrExt_proposition_7_12

set_option autoImplicit false

namespace LE714

open LowErrExt

theorem pmf_sum {α : Type*} [Fintype α] (X : PMF α) : ∑ a, (X a).toReal = 1 := by
  have h := X.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => X.apply_ne_top a), h, ENNReal.toReal_one]

/-- Collision entropy is at most the log of the size of the type. -/
theorem H2_le {α : Type*} [Finite α] (X : PMF α) : H2 X ≤ Real.logb 2 (Nat.card α) := by
  classical
  haveI := Fintype.ofFinite α
  unfold H2
  rw [tsum_fintype, Nat.card_eq_fintype_card]
  have hne : Nonempty α := ⟨X.support_nonempty.some⟩
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α))
    (f := fun a => (X a).toReal)
  rw [pmf_sum X, Finset.card_univ] at hcs
  have hS : 1 / (Fintype.card α : ℝ) ≤ ∑ a, (X a).toReal ^ 2 := by
    rw [div_le_iff₀ hN]; linarith
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hS
  rw [one_div, Real.logb_inv] at hlog
  linarith

theorem bias_left_le_one {A B : Type*} [Fintype A] [Fintype B] (X : PMF A) (Y : PMF B)
    (Ψ : A → B → ℂ) (hΨ : ∀ x y, ‖Ψ x y‖ ≤ 1) : strongBiasLeft X Y Ψ ≤ 1 := by
  unfold strongBiasLeft
  rw [tsum_fintype]
  have h1 : ∀ x, ‖∑' y, ((Y y).toReal : ℂ) * Ψ x y‖ ≤ 1 := by
    intro x
    rw [tsum_fintype]
    refine le_trans (norm_sum_le _ _) ?_
    rw [← pmf_sum Y]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hΨ x y)
  rw [← pmf_sum X]
  exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 x)

theorem bias_right_le_one {A B : Type*} [Fintype A] [Fintype B] (X : PMF A) (Y : PMF B)
    (Ψ : A → B → ℂ) (hΨ : ∀ x y, ‖Ψ x y‖ ≤ 1) : strongBiasRight X Y Ψ ≤ 1 := by
  unfold strongBiasRight
  rw [tsum_fintype]
  have h1 : ∀ y, ‖∑' x, ((X x).toReal : ℂ) * Ψ x y‖ ≤ 1 := by
    intro y
    rw [tsum_fintype]
    refine le_trans (norm_sum_le _ _) ?_
    rw [← pmf_sum X]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hΨ x y)
  rw [← pmf_sum Y]
  exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 y)

theorem ipC_norm {d : ℕ} (q p : Fin d → ℕ) (x : ∀ i, ZMod (q i)) (y : ∀ i, ZMod (p i)) :
    ‖ipC q p x y‖ ≤ 1 := by
  unfold ipC
  rw [norm_prod]
  refine le_of_eq (Finset.prod_eq_one fun i _ => ?_)
  have : 2 * (Real.pi : ℂ) * Complex.I * (((x i).val * (y i).val : ℕ) : ℂ) / (p i : ℂ)
      = ((2 * Real.pi * (((x i).val * (y i).val : ℕ) : ℝ) / (p i : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem card_G {d : ℕ} (q : Fin d → ℕ) :
    (Nat.card (∀ i, ZMod (q i)) : ℝ) = ∏ i, (q i : ℝ) := by
  rw [Nat.card_pi]
  simp [Nat.card_zmod]

theorem H0_univ {α : Type*} : H0 (Set.univ : Set α) = Real.logb 2 (Nat.card α) := by
  unfold H0
  rw [Nat.card_congr (Equiv.Set.univ α)]

theorem pow_cmp (a : ℝ) (ha : a < 0) (P Q : ℝ) (hP : 0 < P) (hPQ : P ≤ Q) :
    a / (P * 4) ≤ 1 / 4 * a / Q := by
  have hQ : 0 < Q := lt_of_lt_of_le hP hPQ
  rw [div_le_div_iff₀ (by positivity) hQ]
  nlinarith

end LE714

open LowErrExt in
theorem solution (m : ℕ) (hm : 2 ≤ m) :
    ∃ C C' : ℝ, 1 ≤ C ∧ 1 ≤ C' ∧
      ∀ {d : ℕ} (q p : Fin d → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (p i)], 0 < d →
        (∀ i, p i ∣ q i) → (∀ i, q i ∣ m) →
          ∀ (X : PMF (∀ i, ZMod (q i))) (Y : PMF (∀ i, ZMod (p i))) (r₁ k₁ k₂ : ℝ),
            IsSpread2 r₁ k₁ Set.univ X → k₂ ≤ H2 Y → C ≤ k₁ →
              strongBiasLeft X Y (ipC q p) ≤
                  (2 : ℝ) ^ (1 / 4 * (r₁ - k₂) / (Real.logb 2 (∏ i, (q i : ℝ)) / k₁) ^ C') ∧
                strongBiasRight X Y (ipC q p) ≤
                  (2 : ℝ) ^ (1 / 4 * (r₁ - k₂) / (Real.logb 2 (∏ i, (q i : ℝ)) / k₁) ^ C') := by
  classical
  obtain ⟨C, C', hC, hC', h634⟩ := corollary_6_34 m hm
  refine ⟨C, C', hC, hC', ?_⟩
  intro d q p _ _ hd hpq hqm X Y r₁ k₁ k₂ hsp hY hCk
  set n : ℝ := Real.logb 2 (∏ i, (q i : ℝ)) with hn
  have hk1 : 0 < k₁ := by linarith
  have hqpos : ∀ i, (1 : ℝ) ≤ q i := fun i => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q i))
  have hppos : ∀ i, (1 : ℝ) ≤ p i := fun i => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (p i))
  have hprodq : (1 : ℝ) ≤ ∏ i, (q i : ℝ) := by
    have := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin d => (1 : ℝ))
      (g := fun i => (q i : ℝ)) (fun _ _ => zero_le_one) (fun i _ => hqpos i)
    simpa using this
  have hn0 : 0 ≤ n := Real.logb_nonneg (by norm_num) hprodq
  have hH0 : H0 (Set.univ : Set (∀ i, ZMod (q i))) = n := by
    rw [LE714.H0_univ, LE714.card_G]
  by_cases hsign : 0 ≤ r₁ - k₂
  · -- trivial bound
    have hexp : (0 : ℝ) ≤ 1 / 4 * (r₁ - k₂) / (n / k₁) ^ C' := by
      apply div_nonneg (by linarith)
      exact Real.rpow_nonneg (div_nonneg hn0 hk1.le) _
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 * (r₁ - k₂) / (n / k₁) ^ C') :=
      Real.one_le_rpow (by norm_num) hexp
    exact ⟨le_trans (LE714.bias_left_le_one X Y _ (LE714.ipC_norm q p)) hone,
      le_trans (LE714.bias_right_le_one X Y _ (LE714.ipC_norm q p)) hone⟩
  · rw [not_le] at hsign
    -- `k₁ ≤ n`
    have hk1n : k₁ ≤ n := by
      by_contra hlt
      rw [not_le] at hlt
      by_cases hr : r₁ ≤ n
      · have himg : ((QuotientAddGroup.mk : (∀ i, ZMod (q i)) →
            (∀ i, ZMod (q i)) ⧸ (⊥ : AddSubgroup (∀ i, ZMod (q i)))) '' Set.univ) = Set.univ :=
          Set.image_univ_of_surjective (QuotientAddGroup.mk_surjective)
        have hcardQ : Nat.card ((∀ i, ZMod (q i)) ⧸ (⊥ : AddSubgroup (∀ i, ZMod (q i))))
            = Nat.card (∀ i, ZMod (q i)) :=
          Nat.card_congr (QuotientAddGroup.quotientBot (G := ∀ i, ZMod (q i))).toEquiv
        have h1 := hsp.2 ⊥ (by
          rw [himg, LE714.H0_univ, hcardQ, LE714.card_G]; exact hr)
        have h2 := LE714.H2_le (X.map (QuotientAddGroup.mk : (∀ i, ZMod (q i)) →
            (∀ i, ZMod (q i)) ⧸ (⊥ : AddSubgroup (∀ i, ZMod (q i)))))
        rw [hcardQ, LE714.card_G] at h2
        linarith
      · rw [not_le] at hr
        have h2 := LE714.H2_le Y
        rw [LE714.card_G] at h2
        have hprodp : (0 : ℝ) < ∏ i, (p i : ℝ) :=
          Finset.prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (hppos i)
        have hpq' : ∏ i, (p i : ℝ) ≤ ∏ i, (q i : ℝ) :=
          Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => by
            exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (q i))) (hpq i))
        have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hprodp hpq'
        linarith
    have htors : ∀ x : (∀ i, ZMod (q i)), m • x = 0 := by
      intro x
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff m (q i)).2 (hqm i), zero_mul]
      rfl
    have hcoset : IsCoset (Set.univ : Set (∀ i, ZMod (q i))) :=
      ⟨0, ⊤, fun x => by simp⟩
    obtain ⟨t, ht, hH2⟩ := h634 (∀ i, ZMod (q i)) htors Set.univ X r₁ k₁ hcoset hsp
      (by rw [hH0]; exact hk1n) hCk
    rw [hH0] at ht hH2
    have h712 := proposition_7_12 hd q p hpq t 0 (n - r₁) k₂ X Y hH2 hY
    have hratio : 1 ≤ n / k₁ := by rw [le_div_iff₀ hk1]; linarith
    have hPQ : (2 : ℝ) ^ t ≤ (n / k₁) ^ C' := by
      have h1 : (2 : ℝ) ^ t = (2 : ℝ) ^ (t : ℝ) := (Real.rpow_natCast 2 t).symm
      have h2 : (2 : ℝ) ^ (t : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (n / k₁) * C') :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [mul_comm]; exact ht)
      rw [Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h2
      rw [h1]; exact h2
    have hexp : (n - (n - r₁) - k₂) / (2 : ℝ) ^ (t + 0 + 2)
        ≤ 1 / 4 * (r₁ - k₂) / (n / k₁) ^ C' := by
      have e1 : n - (n - r₁) - k₂ = r₁ - k₂ := by ring
      have e2 : (2 : ℝ) ^ (t + 0 + 2) = (2 : ℝ) ^ t * 4 := by
        rw [add_zero, pow_add]; norm_num
      rw [e1, e2]
      exact LE714.pow_cmp _ hsign _ _ (by positivity) hPQ
    have hmono := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hexp
    exact ⟨le_trans h712.1 hmono, le_trans h712.2 hmono⟩
