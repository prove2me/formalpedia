-- Prove2me | solution 1 for Erdos4Analytic.maynard_limsup
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T01:42:50.923776+00:00
-- url     : https://prove2.me/submissions/a51949f7-aacf-4948-ab7a-008f184c62bc

import Definitions.hex_d6.hex_7b.Def_Erdos4Core
import Theorems.hex_8c.hex_5c.Thm_LongGapsBetweenPrimes_long_prime_gaps

set_option autoImplicit false

open Filter Asymptotics Topology Real

namespace Erdos4Analytic

/-- The scale appearing in the proved platform theorem
`LongGapsBetweenPrimes.long_prime_gaps`. -/
noncomputable def provedGapScale (x : ℝ) : ℝ :=
  log x * log (log x) ^ 2 * log (log (log (log x))) /
    log (log (log x)) ^ 2

private lemma regular_of_large {x : ℝ}
    (hx : exp (exp (exp 1)) < x) : Erdos4.ScaleRegular x := by
  have h₁ : exp (exp 1) < log x := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos (Real.exp (Real.exp 1))) hx
  have h₂ : exp 1 < log (log x) := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos (Real.exp 1)) h₁
  have h₃ : 1 < log (log (log x)) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h₂
  exact ⟨(Real.exp_pos (Real.exp (Real.exp 1))).trans hx, h₁, h₂, h₃⟩

private lemma regular_log_pos {x : ℝ} (hx : Erdos4.ScaleRegular x) : 0 < log x :=
  (Real.exp_pos (Real.exp 1)).trans hx.log_gt

private lemma regular_log_log_pos {x : ℝ} (hx : Erdos4.ScaleRegular x) :
    0 < log (log x) :=
  (Real.exp_pos 1).trans hx.log_log_gt

private lemma regular_log_log_log_pos {x : ℝ} (hx : Erdos4.ScaleRegular x) :
    0 < log (log (log x)) :=
  zero_lt_one.trans hx.log_log_log_gt_one

private lemma regular_scale_pos {x : ℝ} (hx : Erdos4.ScaleRegular x) :
    0 < Erdos4.largeGapScale x := by
  unfold Erdos4.largeGapScale
  have h₁ := regular_log_pos hx
  have h₂ := regular_log_log_pos hx
  have h₃ := regular_log_log_log_pos hx
  have h₄ : 0 < log (log (log (log x))) := Real.log_pos hx.log_log_log_gt_one
  positivity

private lemma primeGap_cast (n : ℕ) :
    (Erdos4.primeGap n : ℝ) =
      ((n + 1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) := by
  apply Nat.cast_sub
  exact ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2
    (Nat.lt_succ_self n)).le

/-- The key scale comparison. It deliberately does not assert monotonicity of
Maynard's scale: the spare second-logarithm factor in `provedGapScale X`
absorbs both third-logarithm denominators. -/
private lemma mul_largeGapScale_le_provedGapScale {K x X : ℝ}
    (hx : Erdos4.ScaleRegular x) (hX : Erdos4.ScaleRegular X) (hxX : x ≤ X)
    (hK : K * log (log (log X)) ^ 2 ≤ log (log X)) (hK0 : 0 ≤ K) :
    K * Erdos4.largeGapScale x ≤ provedGapScale X := by
  have hA0 := regular_log_pos hx
  have hB0 := regular_log_log_pos hx
  have hE0 := regular_log_log_log_pos hx
  have hD0 : 0 < log (log (log (log x))) := Real.log_pos hx.log_log_log_gt_one
  have hA0' := regular_log_pos hX
  have hB0' := regular_log_log_pos hX
  have hE0' := regular_log_log_log_pos hX
  have hD0' : 0 < log (log (log (log X))) := Real.log_pos hX.log_log_log_gt_one
  have hA : log x ≤ log X := Real.log_le_log hx.positive hxX
  have hB : log (log x) ≤ log (log X) := Real.log_le_log hA0 hA
  have hE : log (log (log x)) ≤ log (log (log X)) := Real.log_le_log hB0 hB
  have hD : log (log (log (log x))) ≤ log (log (log (log X))) :=
    Real.log_le_log hE0 hE
  have hscale : Erdos4.largeGapScale x ≤ log x * log (log x) *
      log (log (log (log x))) := by
    rw [show Erdos4.largeGapScale x =
      (log x * log (log x) * log (log (log (log x)))) /
        log (log (log x)) ^ 2 by unfold Erdos4.largeGapScale; ring]
    exact div_le_self (by positivity) (by nlinarith [hx.log_log_log_gt_one])
  calc
    K * Erdos4.largeGapScale x ≤
        K * (log x * log (log x) * log (log (log (log x)))) :=
      mul_le_mul_of_nonneg_left hscale hK0
    _ ≤ K * (log X * log (log X) * log (log (log (log X)))) := by
      gcongr
    _ ≤ provedGapScale X := by
      unfold provedGapScale
      apply (le_div_iff₀ (sq_pos_of_pos hE0')).2
      calc
        K * (log X * log (log X) * log (log (log (log X)))) *
            log (log (log X)) ^ 2 =
            (log X * log (log (log (log X)))) * log (log X) *
              (K * log (log (log X)) ^ 2) := by ring
        _ ≤ (log X * log (log (log (log X)))) * log (log X) * log (log X) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
        _ = log X * log (log X) ^ 2 * log (log (log (log X))) := by ring

/-- A transparent linear lower bound for the proved scale. -/
private lemma log_log_le_provedGapScale {X : ℝ} (hX : Erdos4.ScaleRegular X)
    (hD : 1 ≤ log (log (log (log X))))
    (hE : log (log (log X)) ^ 2 ≤ log (log X)) :
    log (log X) ≤ provedGapScale X := by
  have hA1 : 1 ≤ log X :=
    (Real.one_le_exp (Real.exp_nonneg 1)).trans hX.log_gt.le
  have hB0 := regular_log_log_pos hX
  have hE0 := regular_log_log_log_pos hX
  unfold provedGapScale
  apply (le_div_iff₀ (sq_pos_of_pos hE0)).2
  calc
    log (log X) * log (log (log X)) ^ 2 ≤ log (log X) * log (log X) :=
      mul_le_mul_of_nonneg_left hE hB0.le
    _ = 1 * log (log X) ^ 2 * 1 := by ring
    _ ≤ log X * log (log X) ^ 2 * log (log (log (log X))) := by
      gcongr

/-- Every fixed multiple of the squared third logarithm is eventually
dominated by the second logarithm. -/
private lemma eventually_mul_log_cubed_sq_le (K : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      K * log (log (log X)) ^ 2 ≤ log (log X) := by
  have hloglog : Tendsto (fun X : ℝ => log (log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hsmall : Tendsto
      (fun X : ℝ => K * log (log (log X)) ^ 2 / log (log X))
      atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        hloglog).const_mul K
  filter_upwards [hsmall.eventually_le_const zero_lt_one,
    hloglog.eventually_gt_atTop 0] with X hsmall hB
  exact (div_le_one hB).mp hsmall

/-- The proved platform large-gap theorem implies the frequent-ratio form of
Maynard's unbounded normalized gaps. -/
theorem maynardRatioUnbounded_of_long_prime_gaps : Erdos4.MaynardRatioUnbounded := by
  obtain ⟨c, X₀, hc, hlarge⟩ := LongGapsBetweenPrimes.long_prime_gaps
  intro C hC
  refine Filter.frequently_atTop.2 fun N => ?_
  let N₀ := max N ⌈exp (exp (exp 1))⌉₊
  let M := (Finset.range (N₀ + 1)).sup (fun i => Erdos4.primeGap i)
  have hloglog : Tendsto (fun X : ℝ => log (log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlog4 : Tendsto (fun X : ℝ => log (log (log (log X)))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp hloglog)
  have hmain : ∀ᶠ X : ℝ in atTop,
      ∃ n, N ≤ n ∧ C < Erdos4.normalizedMaynardGap n := by
    filter_upwards [Filter.eventually_ge_atTop X₀,
      Filter.eventually_gt_atTop (exp (exp (exp 1))),
      hlog4.eventually_ge_atTop 1,
      hloglog.eventually_gt_atTop ((M : ℝ) / c),
      eventually_mul_log_cubed_sq_le (C / c),
      eventually_mul_log_cubed_sq_le 1] with X hX₀ hXT hD hBM hKC hK1
    have hXreg := regular_of_large hXT
    have hscale_lower := log_log_le_provedGapScale hXreg hD (by simpa using hK1)
    obtain ⟨n, hpX, hgap⟩ := hlarge X hX₀
    change c * provedGapScale X <
      (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n at hgap
    have hMc : (M : ℝ) < c * log (log X) := by
      have h := (div_lt_iff₀ hc).mp hBM
      nlinarith
    have hMgap : (M : ℝ) < c * provedGapScale X :=
      hMc.trans_le (mul_le_mul_of_nonneg_left hscale_lower hc.le)
    have hMgap' : (M : ℝ) < (Erdos4.primeGap n : ℝ) := by
      rw [primeGap_cast]
      exact hMgap.trans hgap
    have hnlarge : N₀ < n := by
      by_contra! hn
      have hle : Erdos4.primeGap n ≤ M := by
        apply Finset.le_sup (f := fun i => Erdos4.primeGap i)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
      have hleR : (Erdos4.primeGap n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
      linarith
    have hnT : exp (exp (exp 1)) < (n : ℝ) := by
      apply (Nat.le_ceil (exp (exp (exp 1)))).trans_lt
      exact_mod_cast (lt_of_le_of_lt (le_max_right N ⌈exp (exp (exp 1))⌉₊) hnlarge)
    have hnp : n ≤ n.nth Nat.Prime := by
      have h := Nat.add_two_le_nth_prime n
      omega
    have hpT : exp (exp (exp 1)) < (n.nth Nat.Prime : ℝ) := by
      apply hnT.trans_le
      exact_mod_cast hnp
    have hpreg := regular_of_large hpT
    have hsucc : n.nth Nat.Prime < (n + 1).nth Nat.Prime :=
      (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self n)
    have hp_le_X : (n.nth Nat.Prime : ℝ) ≤ X := by
      have hsuccR : (n.nth Nat.Prime : ℝ) < ((n + 1).nth Nat.Prime : ℝ) := by
        exact_mod_cast hsucc
      exact (hsuccR.trans hpX).le
    have hscale : (C / c) * Erdos4.maynardScale n ≤ provedGapScale X := by
      simpa only [Erdos4.maynardScale] using
        mul_largeGapScale_le_provedGapScale hpreg hXreg hp_le_X hKC
          (div_nonneg hC.le hc.le)
    have hCscale : C * Erdos4.maynardScale n ≤ c * provedGapScale X := by
      have h := mul_le_mul_of_nonneg_left hscale hc.le
      calc
        C * Erdos4.maynardScale n = c * ((C / c) * Erdos4.maynardScale n) := by
          field_simp [hc.ne']
        _ ≤ c * provedGapScale X := h
    refine ⟨n, (le_max_left N ⌈exp (exp (exp 1))⌉₊).trans hnlarge.le, ?_⟩
    change C < (Erdos4.primeGap n : ℝ) / Erdos4.maynardScale n
    apply (lt_div_iff₀ (regular_scale_pos hpreg)).2
    rw [primeGap_cast]
    exact hCscale.trans_lt hgap
  obtain ⟨X, n, hnN, hn⟩ := hmain.exists
  exact ⟨n, hnN, hn⟩

/-- Direct proof of the remaining Erdős 4 analytic child from the proved
platform theorem `LongGapsBetweenPrimes.long_prime_gaps`. -/
theorem maynard_limsup_of_long_prime_gaps :
    limsup (fun n : ℕ => (Erdos4.normalizedMaynardGap n : EReal)) atTop = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro C
  let D : ℝ := max C 0 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hCD : C < D := (le_max_left C 0).trans_lt (lt_add_one (max C 0))
  have hlim : (D : EReal) ≤
      limsup (fun n : ℕ => (Erdos4.normalizedMaynardGap n : EReal)) atTop := by
    apply le_limsup_of_frequently_le'
    exact (maynardRatioUnbounded_of_long_prime_gaps D hD).mono fun n hn =>
      (EReal.coe_lt_coe_iff.mpr hn).le
  exact (EReal.coe_lt_coe_iff.mpr hCD).trans_le hlim

#print axioms maynardRatioUnbounded_of_long_prime_gaps
#print axioms maynard_limsup_of_long_prime_gaps

end Erdos4Analytic

/-- Direct Prove2Me submission candidate for
`Erdos4Analytic.maynard_limsup`. -/
theorem solution :
    limsup (fun n : ℕ => (Erdos4.normalizedMaynardGap n : EReal)) atTop = ⊤ :=
  Erdos4Analytic.maynard_limsup_of_long_prime_gaps

#print axioms solution
