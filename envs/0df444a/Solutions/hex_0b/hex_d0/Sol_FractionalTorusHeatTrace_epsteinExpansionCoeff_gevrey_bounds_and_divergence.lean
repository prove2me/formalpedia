-- Prove2me | solution 1 for FractionalTorusHeatTrace.epsteinExpansionCoeff_gevrey_bounds_and_divergence
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T13:52:22.693394+00:00
-- url     : https://prove2.me/submissions/8f334dc2-325e-4f09-971d-0e3a95570348

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
import Theorems.hex_6b.hex_58.Thm_FractionalTorusHeatTrace_epsteinZeta_summable_and_bound
import Theorems.hex_f5.hex_1c.Thm_FractionalTorusHeatTrace_shortestNonzeroLength_pos_and_le
import Theorems.hex_45.hex_60.Thm_FractionalTorusHeatTrace_classicalThetaTrace_poisson_identity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false

open MeasureTheory Filter

namespace FractionalTorusHeatTrace

/-- Elementary upper bound `k! ≤ k^k` for all `k : ℕ`. -/
private lemma factorial_le_pow_8A (k : ℕ) : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
  have hnat : k.factorial ≤ k ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (k + 1)
        (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k))
  exact_mod_cast hnat

/-- Elementary lower bound `k^k ≤ e^k * k!` for all `k : ℕ`. -/
private lemma pow_le_exp_pow_mul_factorial_8A (k : ℕ) :
    (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsum := Real.sum_le_exp_of_nonneg hk0 (k + 1)
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    refine le_trans ?_ hsum
    exact Finset.single_le_sum
      (f := fun i : ℕ => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hk0 i) (Nat.cast_nonneg i.factorial))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hterm
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rwa [hexp] at h1

/-- Integrability of `x ↦ exp (-x) * x^(s - 1)` on `(0, ∞)` for `s > 0`. -/
private lemma integrableOn_gamma_integrand_8A (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) volume :=
    ((Real.continuous_exp.measurable.comp measurable_neg).mul
      (measurable_id.pow_const (s - 1))).aestronglyMeasurable
  have hint_Ioc : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (s - 1)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))]
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.rpow_nonneg hx0.le (s - 1)]
  have hint_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 1) volume := by
    obtain ⟨N, hN⟩ := exists_nat_ge (s + 1)
    have hdom : IntegrableOn (fun x : ℝ => (N.factorial : ℝ) * x ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        (N.factorial : ℝ)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx1 : 1 ≤ x := le_of_lt hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))]
    have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
      have hterm := Finset.single_le_sum
        (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg i.factorial))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
      exact hterm.trans hsum
    have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
      rw [Real.exp_neg]
      have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
        div_pos (pow_pos hx0 N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
      simpa [inv_div] using inv_anti₀ hpos hexp_ge
    calc
      Real.exp (-x) * x ^ (s - 1)
          ≤ ((N.factorial : ℝ) / x ^ N) * x ^ (s - 1) :=
            mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hx0.le (s - 1))
      _ = (N.factorial : ℝ) * (x ^ (s - 1) / x ^ (N : ℝ)) := by
            rw [Real.rpow_natCast]; ring
      _ = (N.factorial : ℝ) * x ^ (s - 1 - (N : ℝ)) := by
            rw [← Real.rpow_sub hx0]
      _ ≤ (N.factorial : ℝ) * x ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
              (Nat.cast_nonneg N.factorial)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  exact hint_Ioc.union hint_Ioi

/-- Elementary Gamma upper bound without Stirling: `Γ(s) ≤ 2 * s^s` for all `s ≥ 1`. -/
private lemma gamma_le_two_mul_rpow_self_8A (s : ℝ) (hs : 1 ≤ s) :
    Real.Gamma s ≤ 2 * s ^ s := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  let n : ℕ := Nat.floor s
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hs)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn_le : (n : ℝ) ≤ s := Nat.floor_le hs0.le
  have hs_lt : s < (n : ℝ) + 1 := Nat.lt_floor_add_one s
  have hΓ_le : Real.Gamma s ≤ Real.Gamma (n : ℝ) + Real.Gamma ((n : ℝ) + 1) := by
    rw [Real.Gamma_eq_integral hs0, Real.Gamma_eq_integral hn_pos,
      Real.Gamma_eq_integral hn1_pos,
      ← integral_add (integrableOn_gamma_integrand_8A (n : ℝ) hn_pos)
        (integrableOn_gamma_integrand_8A ((n : ℝ) + 1) hn1_pos)]
    refine integral_mono_ae (integrableOn_gamma_integrand_8A s hs0)
      ((integrableOn_gamma_integrand_8A (n : ℝ) hn_pos).add
        (integrableOn_gamma_integrand_8A ((n : ℝ) + 1) hn1_pos))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    have hu0 : 0 < u := hu
    have h1 : ((n : ℝ) + 1) - 1 = (n : ℝ) := by ring
    rw [h1]
    by_cases hu1 : u ≤ 1
    · have hpow : u ^ (s - 1) ≤ u ^ ((n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
      have hnonneg : 0 ≤ Real.exp (-u) * u ^ (n : ℝ) :=
        mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg hu0.le (n : ℝ))
      nlinarith [Real.exp_pos (-u)]
    · push Not at hu1
      have hpow : u ^ (s - 1) ≤ u ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
      have hnonneg : 0 ≤ Real.exp (-u) * u ^ ((n : ℝ) - 1) :=
        mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg hu0.le ((n : ℝ) - 1))
      nlinarith [Real.exp_pos (-u)]
  have hn_sub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have hnat : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
    exact_mod_cast hnat
  have hΓn : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    rw [← hn_sub, Real.Gamma_nat_eq_factorial]
  have hΓn1 : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have hfac_sub : ((n - 1).factorial : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le n 1)
  have hpow_le : (n : ℝ) ^ n ≤ s ^ s := by
    rw [← Real.rpow_natCast (n : ℝ) n]
    exact le_trans (Real.rpow_le_rpow hn_pos.le hn_le hn_pos.le)
      (Real.rpow_le_rpow_of_exponent_le hs hn_le)
  calc
    Real.Gamma s
        ≤ Real.Gamma (n : ℝ) + Real.Gamma ((n : ℝ) + 1) := hΓ_le
    _ = ((n - 1).factorial : ℝ) + (n.factorial : ℝ) := by rw [hΓn, hΓn1]
    _ ≤ 2 * (n.factorial : ℝ) := by linarith
    _ ≤ 2 * (n : ℝ) ^ n := mul_le_mul_of_nonneg_left (factorial_le_pow_8A n) zero_le_two
    _ ≤ 2 * s ^ s := mul_le_mul_of_nonneg_left hpow_le zero_le_two

/-- Elementary Gamma lower bound without Stirling: `exp(-(s + 1)) * s^(s - 1) ≤ Γ(s)`
for all `s ≥ 1`. -/
private lemma gamma_ge_exp_neg_mul_rpow_8A (s : ℝ) (hs : 1 ≤ s) :
    Real.exp (-(s + 1)) * s ^ (s - 1) ≤ Real.Gamma s := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hint_full : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (s - 1)) (Set.Ioi 0) volume :=
    integrableOn_gamma_integrand_8A s hs0
  have hsub : Set.Ioc s (s + 1) ⊆ Set.Ioi (0 : ℝ) := fun u hu => lt_trans hs0 hu.1
  have hmono1 :
      ∫ u in Set.Ioc s (s + 1), Real.exp (-u) * u ^ (s - 1) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (s - 1) :=
    setIntegral_mono_set hint_full
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        have hu0 : 0 < u := hu
        exact mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg hu0.le (s - 1)))
      (ae_of_all volume hsub)
  have hint_Ioc : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (s - 1)) (Set.Ioc s (s + 1)) volume :=
    hint_full.mono_set hsub
  have hvol : (volume (Set.Ioc s (s + 1))).toReal = 1 := by
    rw [Real.volume_Ioc, show s + 1 - s = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hconst_int : IntegrableOn (fun _ : ℝ => Real.exp (-(s + 1)) * s ^ (s - 1))
      (Set.Ioc s (s + 1)) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hmono2 :
      ∫ _ in Set.Ioc s (s + 1), Real.exp (-(s + 1)) * s ^ (s - 1) ≤
      ∫ u in Set.Ioc s (s + 1), Real.exp (-u) * u ^ (s - 1) := by
    refine integral_mono_ae hconst_int hint_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    have hexp : Real.exp (-(s + 1)) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
    have hpow : s ^ (s - 1) ≤ u ^ (s - 1) :=
      Real.rpow_le_rpow hs0.le hu.1.le (by linarith)
    exact mul_le_mul hexp hpow (Real.rpow_nonneg hs0.le (s - 1)) (Real.exp_pos (-u)).le
  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol, one_mul] at hmono2
  rw [Real.Gamma_eq_integral hs0]
  exact le_trans hmono2 hmono1

/-- Euler reflection identity for all `x > 0` (including positive integers where both sides are `0`):
`Γ(1 + x) * sin(π x) / π = -(Γ(-x))⁻¹`. -/
private lemma gamma_reflection_neg_inv_8A (x : ℝ) (hx : 0 < x) :
    Real.Gamma (1 + x) * Real.sin (Real.pi * x) / Real.pi = -(Real.Gamma (-x))⁻¹ := by
  by_cases hsin : Real.sin (Real.pi * x) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hxk : x = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hk_pos : 0 < k := by
      have h0 : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast h0
    have hk_nat : x = (k.toNat : ℝ) := by
      rw [hxk]; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    rw [hsin, mul_zero, zero_div, hk_nat, Real.Gamma_neg_nat_eq_zero, inv_zero, neg_zero]
  · have href := Real.Gamma_mul_Gamma_one_sub (-x)
    rw [show (1 : ℝ) - (-x) = 1 + x by ring, mul_neg, Real.sin_neg] at href
    have hΓne : Real.Gamma (-x) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at href
      have hne : Real.pi / -Real.sin (Real.pi * x) ≠ 0 :=
        div_ne_zero Real.pi_ne_zero (neg_ne_zero.mpr hsin)
      exact hne href.symm
    have hΓ1 : Real.Gamma (1 + x) = -(Real.pi / (Real.sin (Real.pi * x) * Real.Gamma (-x))) := by
      have h1 : Real.Gamma (-x) * Real.Gamma (1 + x) = -(Real.pi / Real.sin (Real.pi * x)) := by
        rw [div_neg] at href; exact href
      have h2 : Real.Gamma (1 + x) = -(Real.pi / Real.sin (Real.pi * x)) / Real.Gamma (-x) :=
        eq_div_of_mul_eq hΓne (by linarith)
      rw [h2, neg_div, div_div]
    rw [hΓ1]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp

private lemma torusCovolume_pos_8A
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    0 < torusCovolume Λ := by
  have hp1 := classicalThetaTrace_poisson_identity d hd Λ 1 one_pos
  have hth_pos : 0 < classicalThetaTrace Λ 1 := by
    rw [hp1.2.2.1]
    have hsp : 0 ≤ spectralNonzeroSum Λ 1 :=
      tsum_nonneg fun k => (Real.exp_pos (-4 * Real.pi ^ 2 * 1 *
        ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)).le
    linarith
  have hfac1 : 0 < (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) (-(d : ℝ) / 2)
  have hfac2 : 0 < 1 + dualSpatialNonzeroSum Λ 1 := by
    have hsp : 0 ≤ dualSpatialNonzeroSum Λ 1 :=
      tsum_nonneg fun n => (Real.exp_pos (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * 1))).le
    linarith
  have heq : classicalThetaTrace Λ 1 =
      torusCovolume Λ * ((4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * (1 + dualSpatialNonzeroSum Λ 1)) := by
    rw [hp1.2.2.2]; ring
  nlinarith [mul_pos hfac1 hfac2]

private lemma gevrey_upper_8A
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ m : ℕ,
      |epsteinExpansionCoeff d Λ α (m + 1)| ≤
        C * R ^ (m + 1) * ((m + 1).factorial : ℝ) ^ (α - 1) := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα1
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  let σ : ℝ := α / 2
  have hσ_gt : (1 / 2 : ℝ) < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < 1 := by dsimp [σ]; linarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨hlpos, _⟩ := shortestNonzeroLength_pos_and_le d hd Λ
  set l : ℝ := shortestNonzeroLength Λ
  have hcov_pos : 0 < torusCovolume Λ := torusCovolume_pos_8A d hd Λ
  obtain ⟨_, hζ_pos, hζ_tail⟩ :=
    epsteinZeta_summable_and_bound d hd Λ ((d : ℝ) + α) (by linarith)
  have hk_le_two_pow : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  ·
    -- 1. Upper Gevrey-(α - 1) coefficient bound
    let D : ℝ := (d : ℝ) / 2 + 1
    have hD_pos : 0 < D := by dsimp [D]; positivity
    let C : ℝ := torusCovolume Λ * Real.pi ^ (-(d : ℝ) / 2 - 1) * l ^ α *
      epsteinZeta Λ ((d : ℝ) + α) * (8 * D ^ ((d : ℝ) / 2))
    let R₁ : ℝ := 2 * (2 : ℝ) ^ σ * (2 : ℝ) ^ ((d : ℝ) / 2) * D ^ σ
    let R : ℝ := (2 : ℝ) ^ α * l ^ (-α) * R₁ * Real.exp α
    have hC_pos : 0 < C := by
      dsimp [C]
      have h1 : 0 < Real.pi ^ (-(d : ℝ) / 2 - 1) := Real.rpow_pos_of_pos Real.pi_pos (-(d : ℝ) / 2 - 1)
      have h2 : 0 < l ^ α := Real.rpow_pos_of_pos hlpos α
      have h3 : 0 < D ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hD_pos ((d : ℝ) / 2)
      positivity
    have hR_pos : 0 < R := by
      dsimp [R, R₁]
      have h1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
      have h2 : 0 < l ^ (-α) := Real.rpow_pos_of_pos hlpos (-α)
      have h3 : 0 < (2 : ℝ) ^ σ := Real.rpow_pos_of_pos two_pos σ
      have h4 : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos two_pos ((d : ℝ) / 2)
      have h5 : 0 < D ^ σ := Real.rpow_pos_of_pos hD_pos σ
      have h6 : 0 < Real.exp α := Real.exp_pos α
      positivity
    refine ⟨C, R, hC_pos, hR_pos, fun m => ?_⟩
    set k : ℕ := m + 1
    set kr : ℝ := (k : ℝ)
    have hk1 : (1 : ℝ) ≤ kr := by dsimp [kr]; exact_mod_cast (by omega : 1 ≤ k)
    have hk0 : 0 < kr := lt_of_lt_of_le zero_lt_one hk1
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    let s₁ : ℝ := 1 + kr * σ
    let s₂ : ℝ := (d : ℝ) / 2 + kr * σ
    have hs₁_ge1 : 1 ≤ s₁ := by dsimp [s₁]; nlinarith
    have hs₂_ge1 : 1 ≤ s₂ := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      dsimp [s₂]; nlinarith
    have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁_ge1
    have hs₂_pos : 0 < s₂ := lt_of_lt_of_le zero_lt_one hs₂_ge1
    -- Bound `|Γ(-kr * σ)⁻¹| ≤ Γ(s₁) / π`
    have hinv_le : |(Real.Gamma (-(kr * α) / 2))⁻¹| ≤ Real.Gamma s₁ / Real.pi := by
      have harg : -(kr * α) / 2 = -(kr * σ) := by dsimp [σ]; ring
      have href := gamma_reflection_neg_inv_8A (kr * σ) (mul_pos hk0 hσ0)
      rw [harg, ← abs_neg, ← href, abs_div, abs_mul,
        abs_of_pos (Real.Gamma_pos_of_pos hs₁_pos), abs_of_pos Real.pi_pos]
      have hsin1 : |Real.sin (Real.pi * (kr * σ))| ≤ 1 := Real.abs_sin_le_one (Real.pi * (kr * σ))
      have hΓ1_pos : 0 < Real.Gamma s₁ := Real.Gamma_pos_of_pos hs₁_pos
      exact div_le_div_of_nonneg_right (by nlinarith) Real.pi_pos.le
    -- Bound `Γ(s₁) ≤ 4 * (2 * 2^σ)^k * kr^(kr * σ)`
    have hΓ₁_le : Real.Gamma s₁ ≤ 4 * (2 * (2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ) := by
      have hbase := gamma_le_two_mul_rpow_self_8A s₁ hs₁_ge1
      have hs₁_le : s₁ ≤ 2 * kr := by dsimp [s₁]; nlinarith
      have h1 : s₁ ^ s₁ = s₁ * s₁ ^ (kr * σ) := by
        dsimp [s₁]; rw [Real.rpow_add hs₁_pos, Real.rpow_one]
      have h2 : s₁ ≤ 2 * (2 : ℝ) ^ k := le_trans hs₁_le
        (mul_le_mul_of_nonneg_left (hk_le_two_pow k) zero_le_two)
      have h3 : s₁ ^ (kr * σ) ≤ ((2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ) := by
        have hstep := Real.rpow_le_rpow hs₁_pos.le hs₁_le (mul_pos hk0 hσ0).le
        rw [Real.mul_rpow zero_le_two hk0.le] at hstep
        have h2pow : (2 : ℝ) ^ (kr * σ) = ((2 : ℝ) ^ σ) ^ k := by
          rw [mul_comm kr σ, Real.rpow_mul zero_le_two, Real.rpow_natCast]
        rwa [h2pow] at hstep
      have hprod : s₁ ^ s₁ ≤ (2 * (2 : ℝ) ^ k) * (((2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ)) := by
        rw [h1]
        exact mul_le_mul h2 h3 (Real.rpow_nonneg hs₁_pos.le (kr * σ)) (by positivity)
      calc
        Real.Gamma s₁ ≤ 2 * s₁ ^ s₁ := hbase
        _ ≤ 2 * ((2 * (2 : ℝ) ^ k) * (((2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ))) :=
              mul_le_mul_of_nonneg_left hprod zero_le_two
        _ = 4 * (2 * (2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ) := by rw [mul_pow]; ring
    -- Bound `Γ(s₂) ≤ 2 * D^(d/2) * (2^(d/2) * D^σ)^k * kr^(kr * σ)`
    have hΓ₂_le : Real.Gamma s₂ ≤
        2 * D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) * D ^ σ) ^ k * kr ^ (kr * σ) := by
      have hbase := gamma_le_two_mul_rpow_self_8A s₂ hs₂_ge1
      have hs₂_le : s₂ ≤ D * kr := by dsimp [s₂, D]; nlinarith
      have h1 : s₂ ^ s₂ = s₂ ^ ((d : ℝ) / 2) * s₂ ^ (kr * σ) := by
        dsimp [s₂]; rw [Real.rpow_add hs₂_pos]
      have h2 : s₂ ^ ((d : ℝ) / 2) ≤ D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k := by
        have ha := Real.rpow_le_rpow hs₂_pos.le hs₂_le (half_pos hd_pos).le
        rw [Real.mul_rpow hD_pos.le hk0.le] at ha
        have hb : kr ^ ((d : ℝ) / 2) ≤ ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k := by
          have hc := Real.rpow_le_rpow hk0.le (hk_le_two_pow k) (half_pos hd_pos).le
          have hd_eq : ((2 : ℝ) ^ k) ^ ((d : ℝ) / 2) = ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k := by
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
              mul_comm (k : ℝ) ((d : ℝ) / 2), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          rwa [hd_eq] at hc
        exact le_trans ha (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hD_pos.le ((d : ℝ) / 2)))
      have h3 : s₂ ^ (kr * σ) ≤ (D ^ σ) ^ k * kr ^ (kr * σ) := by
        have hstep := Real.rpow_le_rpow hs₂_pos.le hs₂_le (mul_pos hk0 hσ0).le
        rw [Real.mul_rpow hD_pos.le hk0.le] at hstep
        have hDpow : D ^ (kr * σ) = (D ^ σ) ^ k := by
          rw [mul_comm kr σ, Real.rpow_mul hD_pos.le, Real.rpow_natCast]
        rwa [hDpow] at hstep
      have hprod : s₂ ^ s₂ ≤
          (D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k) * ((D ^ σ) ^ k * kr ^ (kr * σ)) := by
        rw [h1]
        exact mul_le_mul h2 h3 (Real.rpow_nonneg hs₂_pos.le (kr * σ))
          (mul_nonneg (Real.rpow_nonneg hD_pos.le ((d : ℝ) / 2))
            (pow_nonneg (Real.rpow_nonneg zero_le_two ((d : ℝ) / 2)) k))
      calc
        Real.Gamma s₂ ≤ 2 * s₂ ^ s₂ := hbase
        _ ≤ 2 * ((D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k) *
              ((D ^ σ) ^ k * kr ^ (kr * σ))) :=
              mul_le_mul_of_nonneg_left hprod zero_le_two
        _ = 2 * D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) * D ^ σ) ^ k * kr ^ (kr * σ) := by
              rw [mul_pow]; ring
    -- Relate `kr^(kr * α)` to `(exp α)^k * (k!)^α`
    have hkr_pow : kr ^ (kr * α) ≤ (Real.exp α) ^ k * (k.factorial : ℝ) ^ α := by
      have hfac := pow_le_exp_pow_mul_factorial_8A k
      have hrpow := Real.rpow_le_rpow (pow_nonneg hk0.le k) hfac hα0.le
      have hlhs : (kr ^ k) ^ α = kr ^ (kr * α) := by
        rw [← Real.rpow_natCast kr k, ← Real.rpow_mul hk0.le]
      have hrhs : ((Real.exp 1) ^ k * (k.factorial : ℝ)) ^ α =
          (Real.exp α) ^ k * (k.factorial : ℝ) ^ α := by
        rw [Real.mul_rpow (pow_nonneg (Real.exp_pos 1).le k) (Nat.cast_nonneg k.factorial),
          ← Real.rpow_natCast (Real.exp 1) k, ← Real.rpow_mul (Real.exp_pos 1).le,
          mul_comm (k : ℝ) α, Real.rpow_mul (Real.exp_pos 1).le, Real.rpow_natCast,
          Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
      rw [hlhs, hrhs] at hrpow
      exact hrpow
    -- Epstein zeta tail bound
    have hζ_le : epsteinZeta Λ ((d : ℝ) + kr * α) ≤
        l ^ α * (l ^ (-α)) ^ k * epsteinZeta Λ ((d : ℝ) + α) := by
      have h1 := hζ_tail ((d : ℝ) + kr * α)
        (add_le_add le_rfl (le_mul_of_one_le_left hα0.le hk1))
      have hexp : ((d : ℝ) + α) - ((d : ℝ) + kr * α) = α + (-α) * kr := by ring
      rw [hexp, Real.rpow_add hlpos, Real.rpow_mul hlpos.le, Real.rpow_natCast] at h1
      simpa [mul_assoc] using h1
    have hζ_nonneg : 0 ≤ epsteinZeta Λ ((d : ℝ) + kr * α) :=
      tsum_nonneg fun n => Real.rpow_nonneg (norm_nonneg (n : EuclideanSpace ℝ (Fin d)))
        (-((d : ℝ) + kr * α))
    -- Combine into `|epsteinExpansionCoeff d Λ α k|`
    have hΓ_prod : Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹| ≤
        (8 * D ^ ((d : ℝ) / 2) / Real.pi) * (R₁ * Real.exp α) ^ k * (k.factorial : ℝ) ^ α := by
      have h1 : Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹| ≤
          Real.Gamma s₂ * (Real.Gamma s₁ / Real.pi) :=
        mul_le_mul_of_nonneg_left hinv_le (Real.Gamma_pos_of_pos hs₂_pos).le
      have h2 : Real.Gamma s₂ * Real.Gamma s₁ ≤
          (8 * D ^ ((d : ℝ) / 2)) * R₁ ^ k * kr ^ (kr * α) := by
        have hm := mul_le_mul hΓ₂_le hΓ₁_le (Real.Gamma_pos_of_pos hs₁_pos).le
          (by
            have hD0 : 0 ≤ D ^ ((d : ℝ) / 2) := Real.rpow_nonneg hD_pos.le ((d : ℝ) / 2)
            have h20 : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_nonneg zero_le_two ((d : ℝ) / 2)
            have hDs : 0 ≤ D ^ σ := Real.rpow_nonneg hD_pos.le σ
            have hkr0 : 0 ≤ kr ^ (kr * σ) := Real.rpow_nonneg hk0.le (kr * σ)
            positivity)
        have hkr_comb : kr ^ (kr * σ) * kr ^ (kr * σ) = kr ^ (kr * α) := by
          rw [← Real.rpow_add hk0]; congr 1; dsimp [σ]; ring
        calc
          Real.Gamma s₂ * Real.Gamma s₁
              ≤ (2 * D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) * D ^ σ) ^ k * kr ^ (kr * σ)) *
                  (4 * (2 * (2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ)) := hm
          _ = (8 * D ^ ((d : ℝ) / 2)) *
                (((2 * (2 : ℝ) ^ σ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * D ^ σ)) ^ k) *
                (kr ^ (kr * σ) * kr ^ (kr * σ)) := by rw [mul_pow]; ring
          _ = (8 * D ^ ((d : ℝ) / 2)) * R₁ ^ k * kr ^ (kr * α) := by
                rw [hkr_comb]; dsimp [R₁]; ring
      have h3 : Real.Gamma s₂ * (Real.Gamma s₁ / Real.pi) ≤
          (8 * D ^ ((d : ℝ) / 2) / Real.pi) * R₁ ^ k * kr ^ (kr * α) := by
        calc
          Real.Gamma s₂ * (Real.Gamma s₁ / Real.pi)
              = (Real.Gamma s₂ * Real.Gamma s₁) / Real.pi := by ring
          _ ≤ (8 * D ^ ((d : ℝ) / 2) * R₁ ^ k * kr ^ (kr * α)) / Real.pi :=
              div_le_div_of_nonneg_right h2 Real.pi_pos.le
          _ = (8 * D ^ ((d : ℝ) / 2) / Real.pi) * R₁ ^ k * kr ^ (kr * α) := by ring
      have h4 : (8 * D ^ ((d : ℝ) / 2) / Real.pi) * R₁ ^ k * kr ^ (kr * α) ≤
          (8 * D ^ ((d : ℝ) / 2) / Real.pi) * R₁ ^ k *
            ((Real.exp α) ^ k * (k.factorial : ℝ) ^ α) := by
        refine mul_le_mul_of_nonneg_left hkr_pow ?_
        have hD0 : 0 ≤ D ^ ((d : ℝ) / 2) := Real.rpow_nonneg hD_pos.le ((d : ℝ) / 2)
        have hR1_0 : 0 ≤ R₁ := by
          dsimp [R₁]
          have ha : 0 ≤ (2 : ℝ) ^ σ := Real.rpow_nonneg zero_le_two σ
          have hb : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_nonneg zero_le_two ((d : ℝ) / 2)
          have hc : 0 ≤ D ^ σ := Real.rpow_nonneg hD_pos.le σ
          positivity
        positivity
      calc
        Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹|
            ≤ (8 * D ^ ((d : ℝ) / 2) / Real.pi) * R₁ ^ k *
                ((Real.exp α) ^ k * (k.factorial : ℝ) ^ α) := le_trans h1 (le_trans h3 h4)
        _ = (8 * D ^ ((d : ℝ) / 2) / Real.pi) * (R₁ * Real.exp α) ^ k *
              (k.factorial : ℝ) ^ α := by rw [mul_pow]; ring
    have habs_eq : |epsteinExpansionCoeff d Λ α k| =
        torusCovolume Λ * ((k.factorial : ℝ)⁻¹ * (((2 : ℝ) ^ α) ^ k * Real.pi ^ (-(d : ℝ) / 2)) *
          (Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹|) *
          epsteinZeta Λ ((d : ℝ) + kr * α)) := by
      unfold epsteinExpansionCoeff
      have h2pow : (2 : ℝ) ^ (kr * α) = ((2 : ℝ) ^ α) ^ k := by
        rw [mul_comm kr α, Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hs2_eq : ((d : ℝ) + kr * α) / 2 = s₂ := by dsimp [s₂, σ]; ring
      rw [h2pow, hs2_eq, div_eq_mul_inv (Real.Gamma s₂),
        abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_pow,
        abs_neg, abs_one, one_pow, one_div,
        abs_of_pos hcov_pos,
        abs_of_pos hfac_pos,
        abs_of_pos (pow_pos (Real.rpow_pos_of_pos two_pos α) k),
        abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos (-(d : ℝ) / 2)),
        abs_of_pos (Real.Gamma_pos_of_pos hs₂_pos),
        abs_of_nonneg hζ_nonneg]
    have hfac_div : (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ) ^ α = (k.factorial : ℝ) ^ (α - 1) := by
      rw [mul_comm, ← div_eq_mul_inv]
      conv_lhs => rhs; rw [← Real.rpow_one (k.factorial : ℝ)]
      rw [← Real.rpow_sub hfac_pos]
    have hπ_comb : Real.pi ^ (-(d : ℝ) / 2) / Real.pi = Real.pi ^ (-(d : ℝ) / 2 - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one Real.pi]
      rw [← Real.rpow_sub Real.pi_pos]
    rw [habs_eq]
    have hstep_mid : (Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹|) *
          epsteinZeta Λ ((d : ℝ) + kr * α) ≤
        ((8 * D ^ ((d : ℝ) / 2) / Real.pi) * (R₁ * Real.exp α) ^ k * (k.factorial : ℝ) ^ α) *
          (l ^ α * (l ^ (-α)) ^ k * epsteinZeta Λ ((d : ℝ) + α)) :=
      mul_le_mul hΓ_prod hζ_le hζ_nonneg (by
        have hD0 : 0 ≤ D ^ ((d : ℝ) / 2) := Real.rpow_nonneg hD_pos.le ((d : ℝ) / 2)
        have hR1_0 : 0 ≤ R₁ := by
          dsimp [R₁]
          have ha : 0 ≤ (2 : ℝ) ^ σ := Real.rpow_nonneg zero_le_two σ
          have hb : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_nonneg zero_le_two ((d : ℝ) / 2)
          have hc : 0 ≤ D ^ σ := Real.rpow_nonneg hD_pos.le σ
          positivity
        have hkf0 : 0 ≤ (k.factorial : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg k.factorial) α
        positivity)
    have hpre_nonneg : 0 ≤ torusCovolume Λ *
        ((k.factorial : ℝ)⁻¹ * (((2 : ℝ) ^ α) ^ k * Real.pi ^ (-(d : ℝ) / 2))) := by
      have h20 : 0 ≤ ((2 : ℝ) ^ α) ^ k := pow_nonneg (Real.rpow_nonneg zero_le_two α) k
      have hpi0 : 0 ≤ Real.pi ^ (-(d : ℝ) / 2) := Real.rpow_nonneg Real.pi_pos.le (-(d : ℝ) / 2)
      positivity
    have hmul := mul_le_mul_of_nonneg_left hstep_mid hpre_nonneg
    calc
      torusCovolume Λ * ((k.factorial : ℝ)⁻¹ * (((2 : ℝ) ^ α) ^ k * Real.pi ^ (-(d : ℝ) / 2)) *
          (Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹|) *
          epsteinZeta Λ ((d : ℝ) + kr * α))
          = (torusCovolume Λ * ((k.factorial : ℝ)⁻¹ * (((2 : ℝ) ^ α) ^ k *
              Real.pi ^ (-(d : ℝ) / 2)))) *
              ((Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹|) *
                epsteinZeta Λ ((d : ℝ) + kr * α)) := by ring
      _ ≤ (torusCovolume Λ * ((k.factorial : ℝ)⁻¹ * (((2 : ℝ) ^ α) ^ k *
              Real.pi ^ (-(d : ℝ) / 2)))) *
              (((8 * D ^ ((d : ℝ) / 2) / Real.pi) * (R₁ * Real.exp α) ^ k *
                (k.factorial : ℝ) ^ α) *
                (l ^ α * (l ^ (-α)) ^ k * epsteinZeta Λ ((d : ℝ) + α))) := hmul
      _ = (torusCovolume Λ * (Real.pi ^ (-(d : ℝ) / 2) / Real.pi) * l ^ α *
              epsteinZeta Λ ((d : ℝ) + α) * (8 * D ^ ((d : ℝ) / 2))) *
            ((((2 : ℝ) ^ α) ^ k * (l ^ (-α)) ^ k) * (R₁ * Real.exp α) ^ k) *
            ((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ) ^ α) := by ring
      _ = C * R ^ k * (k.factorial : ℝ) ^ (α - 1) := by
            rw [hπ_comb, hfac_div]; dsimp [C, R]; rw [← mul_pow, ← mul_pow]; ring

private lemma gevrey_lower_8A
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ N : ℕ, ∃ m ≥ N,
      c * r ^ (m + 1) * ((m + 1).factorial : ℝ) ^ (α - 1) ≤
        |epsteinExpansionCoeff d Λ α (m + 1)| := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα1
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  let σ : ℝ := α / 2
  have hσ_gt : (1 / 2 : ℝ) < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < 1 := by dsimp [σ]; linarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨hlpos, _⟩ := shortestNonzeroLength_pos_and_le d hd Λ
  have hcov_pos : 0 < torusCovolume Λ := torusCovolume_pos_8A d hd Λ
  have hk_le_two_pow : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  ·
    -- Extract a nonzero vector `v₀ ∈ Λ \ {0}`
    have hex_v0 : ∃ v₀ ∈ Λ, v₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hempty : { r : ℝ | ∃ v ∈ Λ, v ≠ 0 ∧ r = ‖v‖ } = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro v hvL hv0
        exact absurd (hall v hvL) hv0
      have hl0 : shortestNonzeroLength Λ = 0 := by
        unfold shortestNonzeroLength
        rw [hempty, Real.sInf_empty]
      linarith
    obtain ⟨v₀, hv₀L, hv₀ne⟩ := hex_v0
    let n₀ : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } := ⟨⟨v₀, hv₀L⟩, hv₀ne⟩
    set r₀ : ℝ := ‖v₀‖
    have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hv₀ne
    have hsin_pos : 0 < Real.sin (Real.pi * σ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hσ0) (by nlinarith [Real.pi_pos])
    let c : ℝ := torusCovolume Λ * Real.pi ^ (-(d : ℝ) / 2 - 1) *
      ((1 / 2 : ℝ) * Real.sin (Real.pi * σ)) * r₀ ^ (-(d : ℝ)) *
      (Real.exp (-2) * Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1))
    let r : ℝ := (2 : ℝ) ^ α * r₀ ^ (-α) * (Real.exp (-α) * σ ^ α / 2)
    have hc_pos : 0 < c := by
      dsimp [c]
      have h1 : 0 < Real.pi ^ (-(d : ℝ) / 2 - 1) := Real.rpow_pos_of_pos Real.pi_pos (-(d : ℝ) / 2 - 1)
      have h2 : 0 < r₀ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hr₀_pos (-(d : ℝ))
      have h3 : 0 < Real.exp (-2) := Real.exp_pos (-2)
      have h4 : 0 < Real.exp (-((d : ℝ) / 2 + 1)) := Real.exp_pos (-((d : ℝ) / 2 + 1))
      positivity
    have hr_pos : 0 < r := by
      dsimp [r]
      have h1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
      have h2 : 0 < r₀ ^ (-α) := Real.rpow_pos_of_pos hr₀_pos (-α)
      have h3 : 0 < Real.exp (-α) := Real.exp_pos (-α)
      have h4 : 0 < σ ^ α := Real.rpow_pos_of_pos hσ0 α
      positivity
    refine ⟨c, r, hc_pos, hr_pos, fun N => ?_⟩
    -- Pick `m ∈ {N, N + 1}` with `|sin(π * (m + 1) * σ)| ≥ (1/2) * sin(π * σ)`
    have hsin_pick : ∃ m ≥ N,
        (1 / 2 : ℝ) * Real.sin (Real.pi * σ) ≤
          |Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ))| := by
      set x : ℝ := Real.pi * (((N + 1 : ℕ) : ℝ) * σ)
      set y : ℝ := Real.pi * (((N + 2 : ℕ) : ℝ) * σ)
      have hyx : y - x = Real.pi * σ := by dsimp [x, y]; push_cast; ring
      have hsum_ge : Real.sin (Real.pi * σ) ≤ |Real.sin y| + |Real.sin x| := by
        rw [← hyx, Real.sin_sub]
        have h0 : 0 ≤ Real.sin y * Real.cos x - Real.cos y * Real.sin x := by
          rw [← Real.sin_sub, hyx]; exact hsin_pos.le
        rw [← abs_of_nonneg h0]
        calc
          |Real.sin y * Real.cos x - Real.cos y * Real.sin x|
              ≤ |Real.sin y * Real.cos x| + |Real.cos y * Real.sin x| := abs_sub _ _
          _ = |Real.sin y| * |Real.cos x| + |Real.cos y| * |Real.sin x| := by
                rw [abs_mul, abs_mul]
          _ ≤ |Real.sin y| * 1 + 1 * |Real.sin x| := by
                have hc1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
                have hc2 : |Real.cos y| ≤ 1 := Real.abs_cos_le_one y
                nlinarith [abs_nonneg (Real.sin y), abs_nonneg (Real.sin x)]
          _ = |Real.sin y| + |Real.sin x| := by ring
      by_cases hx : (1 / 2 : ℝ) * Real.sin (Real.pi * σ) ≤ |Real.sin x|
      · exact ⟨N, le_rfl, hx⟩
      · exact ⟨N + 1, Nat.le_succ N, by linarith⟩
    obtain ⟨m, hmN, hsin_lb⟩ := hsin_pick
    refine ⟨m, hmN, ?_⟩
    set k : ℕ := m + 1
    set kr : ℝ := (k : ℝ)
    have hk1 : (1 : ℝ) ≤ kr := by dsimp [kr]; exact_mod_cast (by omega : 1 ≤ k)
    have hk0 : 0 < kr := lt_of_lt_of_le zero_lt_one hk1
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    let s₁ : ℝ := 1 + kr * σ
    let s₂ : ℝ := (d : ℝ) / 2 + kr * σ
    have hs₁_ge1 : 1 ≤ s₁ := by dsimp [s₁]; nlinarith
    have hs₂_ge1 : 1 ≤ s₂ := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      dsimp [s₂]; nlinarith
    have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁_ge1
    have hs₂_pos : 0 < s₂ := lt_of_lt_of_le zero_lt_one hs₂_ge1
    -- Lower bound on `Γ(s₁)`
    have hΓ₁_lb : Real.exp (-2) * (Real.exp (-σ) * σ ^ σ) ^ k * kr ^ (kr * σ) ≤ Real.Gamma s₁ := by
      have hbase := gamma_ge_exp_neg_mul_rpow_8A s₁ hs₁_ge1
      have hexp : Real.exp (-(s₁ + 1)) = Real.exp (-2) * (Real.exp (-σ)) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; dsimp [s₁]; ring
      have hpow : (σ ^ σ) ^ k * kr ^ (kr * σ) ≤ s₁ ^ (s₁ - 1) := by
        have hsub : s₁ - 1 = kr * σ := by dsimp [s₁]; ring
        rw [hsub]
        have hle : kr * σ ≤ s₁ := by dsimp [s₁]; linarith
        have hstep := Real.rpow_le_rpow (mul_pos hk0 hσ0).le hle (mul_pos hk0 hσ0).le
        rw [Real.mul_rpow hk0.le hσ0.le] at hstep
        have hσpow : σ ^ (kr * σ) = (σ ^ σ) ^ k := by
          rw [mul_comm kr σ, Real.rpow_mul hσ0.le, Real.rpow_natCast]
        rw [hσpow, mul_comm] at hstep
        exact hstep
      have h1 := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-(s₁ + 1))).le
      rw [hexp] at h1
      calc
        Real.exp (-2) * (Real.exp (-σ) * σ ^ σ) ^ k * kr ^ (kr * σ)
            = Real.exp (-2) * (Real.exp (-σ)) ^ k * ((σ ^ σ) ^ k * kr ^ (kr * σ)) := by
              rw [mul_pow]; ring
        _ ≤ Real.exp (-(s₁ + 1)) * s₁ ^ (s₁ - 1) := by rw [hexp]; exact h1
        _ ≤ Real.Gamma s₁ := hbase
    -- Lower bound on `Γ(s₂)`
    have hΓ₂_lb : (Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1)) *
        (Real.exp (-σ) * σ ^ σ / 2) ^ k * kr ^ (kr * σ) ≤ Real.Gamma s₂ := by
      have hbase := gamma_ge_exp_neg_mul_rpow_8A s₂ hs₂_ge1
      have hexp : Real.exp (-(s₂ + 1)) = Real.exp (-((d : ℝ) / 2 + 1)) * (Real.exp (-σ)) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; dsimp [s₂]; ring
      have hs₂_le : s₂ ≤ ((d : ℝ) + 1) * (2 : ℝ) ^ k := by
        have h1 : s₂ ≤ ((d : ℝ) + 1) * kr := by dsimp [s₂]; nlinarith
        exact le_trans h1 (mul_le_mul_of_nonneg_left (hk_le_two_pow k) (by positivity))
      have hs₂_inv : (((d : ℝ) + 1)⁻¹ * (2⁻¹ : ℝ) ^ k) ≤ s₂ ^ ((d : ℝ) / 2 - 1) := by
        have h1 : s₂ ^ (-1 : ℝ) ≤ s₂ ^ ((d : ℝ) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_le hs₂_ge1 (by linarith)
        rw [Real.rpow_neg_one] at h1
        have h2 : (((d : ℝ) + 1) * (2 : ℝ) ^ k)⁻¹ ≤ s₂⁻¹ := inv_anti₀ hs₂_pos hs₂_le
        rw [mul_inv, ← inv_pow] at h2
        exact le_trans h2 h1
      have hpow1 : (σ ^ σ) ^ k * kr ^ (kr * σ) ≤ s₂ ^ (kr * σ) := by
        have hle : kr * σ ≤ s₂ := by dsimp [s₂]; linarith
        have hstep := Real.rpow_le_rpow (mul_pos hk0 hσ0).le hle (mul_pos hk0 hσ0).le
        rw [Real.mul_rpow hk0.le hσ0.le] at hstep
        have hσpow : σ ^ (kr * σ) = (σ ^ σ) ^ k := by
          rw [mul_comm kr σ, Real.rpow_mul hσ0.le, Real.rpow_natCast]
        rw [hσpow, mul_comm] at hstep
        exact hstep
      have hs₂_split : s₂ ^ (s₂ - 1) = s₂ ^ (kr * σ) * s₂ ^ ((d : ℝ) / 2 - 1) := by
        rw [← Real.rpow_add hs₂_pos]; congr 1; dsimp [s₂]; ring
      have hpow : ((σ ^ σ) ^ k * kr ^ (kr * σ)) * (((d : ℝ) + 1)⁻¹ * (2⁻¹ : ℝ) ^ k) ≤ s₂ ^ (s₂ - 1) := by
        rw [hs₂_split]
        exact mul_le_mul hpow1 hs₂_inv (by positivity) (Real.rpow_nonneg hs₂_pos.le (kr * σ))
      have h1 := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-(s₂ + 1))).le
      rw [hexp] at h1
      calc
        (Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1)) *
            (Real.exp (-σ) * σ ^ σ / 2) ^ k * kr ^ (kr * σ)
            = Real.exp (-((d : ℝ) / 2 + 1)) * (Real.exp (-σ)) ^ k *
                (((σ ^ σ) ^ k * kr ^ (kr * σ)) * (((d : ℝ) + 1)⁻¹ * (2⁻¹ : ℝ) ^ k)) := by
              rw [div_eq_mul_inv (Real.exp (-σ) * σ ^ σ), mul_pow, mul_pow, div_eq_mul_inv]; ring
        _ ≤ Real.exp (-(s₂ + 1)) * s₂ ^ (s₂ - 1) := by rw [hexp]; exact h1
        _ ≤ Real.Gamma s₂ := hbase
    -- Lower bound on `|Γ(-kr * α / 2)⁻¹|`
    have hinv_lb : Real.Gamma s₁ * ((1 / 2 : ℝ) * Real.sin (Real.pi * σ)) / Real.pi ≤
        |(Real.Gamma (-(kr * α) / 2))⁻¹| := by
      have harg : -(kr * α) / 2 = -(kr * σ) := by dsimp [σ]; ring
      have href := gamma_reflection_neg_inv_8A (kr * σ) (mul_pos hk0 hσ0)
      rw [harg, ← abs_neg, ← href, abs_div, abs_mul,
        abs_of_pos (Real.Gamma_pos_of_pos hs₁_pos), abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsin_lb (Real.Gamma_pos_of_pos hs₁_pos).le) Real.pi_pos.le
    -- Lower bound on `epsteinZeta Λ (d + kr * α)` via `n₀`
    have hζ_lb : r₀ ^ (-(d : ℝ)) * (r₀ ^ (-α)) ^ k ≤ epsteinZeta Λ ((d : ℝ) + kr * α) := by
      have hsum_k := (epsteinZeta_summable_and_bound d hd Λ ((d : ℝ) + kr * α)
        (lt_add_of_pos_right (d : ℝ) (mul_pos hk0 hα0))).1
      have hle_tsum : r₀ ^ (-((d : ℝ) + kr * α)) ≤ epsteinZeta Λ ((d : ℝ) + kr * α) :=
        hsum_k.le_tsum n₀ fun n _ =>
          Real.rpow_nonneg (norm_nonneg (n : EuclideanSpace ℝ (Fin d))) (-((d : ℝ) + kr * α))
      have hsplit : r₀ ^ (-((d : ℝ) + kr * α)) = r₀ ^ (-(d : ℝ)) * (r₀ ^ (-α)) ^ k := by
        rw [show -((d : ℝ) + kr * α) = -(d : ℝ) + (-α) * kr by ring,
          Real.rpow_add hr₀_pos, Real.rpow_mul hr₀_pos.le, Real.rpow_natCast]
      rwa [hsplit] at hle_tsum
    have hζ_nonneg : 0 ≤ epsteinZeta Λ ((d : ℝ) + kr * α) :=
      tsum_nonneg fun n => Real.rpow_nonneg (norm_nonneg (n : EuclideanSpace ℝ (Fin d)))
        (-((d : ℝ) + kr * α))
    -- Relate `(k!)^α ≤ kr^(kr * α)`
    have hfac_le_kr : (k.factorial : ℝ) ^ α ≤ kr ^ (kr * α) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg k.factorial) (factorial_le_pow_8A k) hα0.le
      have hrhs : (kr ^ k) ^ α = kr ^ (kr * α) := by
        rw [← Real.rpow_natCast kr k, ← Real.rpow_mul hk0.le]
      rwa [hrhs] at h1
    -- Combine product `Γ(s₂) * |Γ(-kr * α / 2)⁻¹|`
    have hΓ_prod_lb :
        (Real.exp (-2) * Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1)) *
          (((1 / 2 : ℝ) * Real.sin (Real.pi * σ)) / Real.pi) *
          (Real.exp (-α) * σ ^ α / 2) ^ k * (k.factorial : ℝ) ^ α ≤
        Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹| := by
      have h1 : Real.Gamma s₂ * (Real.Gamma s₁ * ((1 / 2 : ℝ) * Real.sin (Real.pi * σ)) / Real.pi) ≤
          Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹| :=
        mul_le_mul_of_nonneg_left hinv_lb (Real.Gamma_pos_of_pos hs₂_pos).le
      have h2 : (Real.exp (-2) * Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1)) *
            (Real.exp (-α) * σ ^ α / 2) ^ k * kr ^ (kr * α) ≤
          Real.Gamma s₂ * Real.Gamma s₁ := by
        have hm := mul_le_mul hΓ₂_lb hΓ₁_lb (by
          have hσ0p : 0 ≤ σ ^ σ := Real.rpow_nonneg hσ0.le σ
          have hkr0 : 0 ≤ kr ^ (kr * σ) := Real.rpow_nonneg hk0.le (kr * σ)
          positivity) (Real.Gamma_pos_of_pos hs₂_pos).le
        have hexp_comb : Real.exp (-σ) * Real.exp (-σ) = Real.exp (-α) := by
          rw [← Real.exp_add]; congr 1; dsimp [σ]; ring
        have hσ_comb : σ ^ σ * σ ^ σ = σ ^ α := by
          rw [← Real.rpow_add hσ0]; congr 1; dsimp [σ]; ring
        have hkr_comb : kr ^ (kr * σ) * kr ^ (kr * σ) = kr ^ (kr * α) := by
          rw [← Real.rpow_add hk0]; congr 1; dsimp [σ]; ring
        have hbase_eq : (Real.exp (-σ) * σ ^ σ / 2) * (Real.exp (-σ) * σ ^ σ) =
            Real.exp (-α) * σ ^ α / 2 := by
          calc
            (Real.exp (-σ) * σ ^ σ / 2) * (Real.exp (-σ) * σ ^ σ)
                = (Real.exp (-σ) * Real.exp (-σ)) * (σ ^ σ * σ ^ σ) / 2 := by ring
            _ = Real.exp (-α) * σ ^ α / 2 := by rw [hexp_comb, hσ_comb]
        calc
          (Real.exp (-2) * Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1)) *
              (Real.exp (-α) * σ ^ α / 2) ^ k * kr ^ (kr * α)
              = ((Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1)) *
                  (Real.exp (-σ) * σ ^ σ / 2) ^ k * kr ^ (kr * σ)) *
                (Real.exp (-2) * (Real.exp (-σ) * σ ^ σ) ^ k * kr ^ (kr * σ)) := by
                  rw [← hbase_eq, mul_pow, ← hkr_comb]; ring
          _ ≤ Real.Gamma s₂ * Real.Gamma s₁ := hm
      have h3 : (Real.exp (-2) * Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1)) *
            (Real.exp (-α) * σ ^ α / 2) ^ k * (k.factorial : ℝ) ^ α ≤
          Real.Gamma s₂ * Real.Gamma s₁ := by
        refine le_trans ?_ h2
        have hσa : 0 ≤ σ ^ α := Real.rpow_nonneg hσ0.le α
        exact mul_le_mul_of_nonneg_left hfac_le_kr (by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3
        (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hsin_pos.le) Real.pi_pos.le)
      have hrew_rhs : (Real.Gamma s₂ * Real.Gamma s₁) *
          (((1 / 2 : ℝ) * Real.sin (Real.pi * σ)) / Real.pi) =
          Real.Gamma s₂ * (Real.Gamma s₁ * ((1 / 2 : ℝ) * Real.sin (Real.pi * σ)) / Real.pi) := by
        ring
      rw [hrew_rhs] at h4
      calc
        (Real.exp (-2) * Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1)) *
            (((1 / 2 : ℝ) * Real.sin (Real.pi * σ)) / Real.pi) *
            (Real.exp (-α) * σ ^ α / 2) ^ k * (k.factorial : ℝ) ^ α
            = ((Real.exp (-2) * Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1)) *
                (Real.exp (-α) * σ ^ α / 2) ^ k * (k.factorial : ℝ) ^ α) *
              (((1 / 2 : ℝ) * Real.sin (Real.pi * σ)) / Real.pi) := by ring
        _ ≤ Real.Gamma s₂ * (Real.Gamma s₁ * ((1 / 2 : ℝ) * Real.sin (Real.pi * σ)) / Real.pi) := h4
        _ ≤ Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹| := h1
    have habs_eq : |epsteinExpansionCoeff d Λ α k| =
        torusCovolume Λ * ((k.factorial : ℝ)⁻¹ * (((2 : ℝ) ^ α) ^ k * Real.pi ^ (-(d : ℝ) / 2)) *
          (Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹|) *
          epsteinZeta Λ ((d : ℝ) + kr * α)) := by
      unfold epsteinExpansionCoeff
      have h2pow : (2 : ℝ) ^ (kr * α) = ((2 : ℝ) ^ α) ^ k := by
        rw [mul_comm kr α, Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hs2_eq : ((d : ℝ) + kr * α) / 2 = s₂ := by dsimp [s₂, σ]; ring
      rw [h2pow, hs2_eq, div_eq_mul_inv (Real.Gamma s₂),
        abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_pow,
        abs_neg, abs_one, one_pow, one_div,
        abs_of_pos hcov_pos,
        abs_of_pos hfac_pos,
        abs_of_pos (pow_pos (Real.rpow_pos_of_pos two_pos α) k),
        abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos (-(d : ℝ) / 2)),
        abs_of_pos (Real.Gamma_pos_of_pos hs₂_pos),
        abs_of_nonneg hζ_nonneg]
    have hfac_div : (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ) ^ α = (k.factorial : ℝ) ^ (α - 1) := by
      rw [mul_comm, ← div_eq_mul_inv]
      conv_lhs => rhs; rw [← Real.rpow_one (k.factorial : ℝ)]
      rw [← Real.rpow_sub hfac_pos]
    have hπ_comb : Real.pi ^ (-(d : ℝ) / 2) / Real.pi = Real.pi ^ (-(d : ℝ) / 2 - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one Real.pi]
      rw [← Real.rpow_sub Real.pi_pos]
    rw [habs_eq]
    have hmid_lb := mul_le_mul hΓ_prod_lb hζ_lb
      (mul_nonneg (Real.rpow_nonneg hr₀_pos.le (-(d : ℝ)))
        (pow_nonneg (Real.rpow_nonneg hr₀_pos.le (-α)) k))
      (mul_nonneg (Real.Gamma_pos_of_pos hs₂_pos).le (abs_nonneg _))
    have hpre_nonneg : 0 ≤ torusCovolume Λ *
        ((k.factorial : ℝ)⁻¹ * (((2 : ℝ) ^ α) ^ k * Real.pi ^ (-(d : ℝ) / 2))) := by
      have h20 : 0 ≤ ((2 : ℝ) ^ α) ^ k := pow_nonneg (Real.rpow_nonneg zero_le_two α) k
      have hpi0 : 0 ≤ Real.pi ^ (-(d : ℝ) / 2) := Real.rpow_nonneg Real.pi_pos.le (-(d : ℝ) / 2)
      positivity
    have hmul := mul_le_mul_of_nonneg_left hmid_lb hpre_nonneg
    calc
      c * r ^ k * (k.factorial : ℝ) ^ (α - 1)
          = (torusCovolume Λ * (Real.pi ^ (-(d : ℝ) / 2) / Real.pi) *
              ((1 / 2 : ℝ) * Real.sin (Real.pi * σ)) * r₀ ^ (-(d : ℝ)) *
              (Real.exp (-2) * Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1))) *
            ((((2 : ℝ) ^ α) ^ k * (r₀ ^ (-α)) ^ k) * (Real.exp (-α) * σ ^ α / 2) ^ k) *
            ((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ) ^ α) := by
              rw [hπ_comb, hfac_div]; dsimp [c, r]; rw [← mul_pow, ← mul_pow]
      _ = (torusCovolume Λ * ((k.factorial : ℝ)⁻¹ * (((2 : ℝ) ^ α) ^ k *
              Real.pi ^ (-(d : ℝ) / 2)))) *
            (((Real.exp (-2) * Real.exp (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 1)) *
                (((1 / 2 : ℝ) * Real.sin (Real.pi * σ)) / Real.pi) *
                (Real.exp (-α) * σ ^ α / 2) ^ k * (k.factorial : ℝ) ^ α) *
              (r₀ ^ (-(d : ℝ)) * (r₀ ^ (-α)) ^ k)) := by ring
      _ ≤ (torusCovolume Λ * ((k.factorial : ℝ)⁻¹ * (((2 : ℝ) ^ α) ^ k *
              Real.pi ^ (-(d : ℝ) / 2)))) *
            ((Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹|) *
              epsteinZeta Λ ((d : ℝ) + kr * α)) := hmul
      _ = torusCovolume Λ * ((k.factorial : ℝ)⁻¹ * (((2 : ℝ) ^ α) ^ k *
              Real.pi ^ (-(d : ℝ) / 2)) *
            (Real.Gamma s₂ * |(Real.Gamma (-(kr * α) / 2))⁻¹|) *
            epsteinZeta Λ ((d : ℝ) + kr * α)) := by ring

private lemma gevrey_div_8A
    (d : ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) (hα1 : 1 < α)
    (hlower : ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ N : ℕ, ∃ m ≥ N,
      c * r ^ (m + 1) * ((m + 1).factorial : ℝ) ^ (α - 1) ≤
        |epsteinExpansionCoeff d Λ α (m + 1)|) :
    ∀ t : ℝ, t ≠ 0 →
      ¬ Summable (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1)) := by
  ·
    intro t ht hsum
    obtain ⟨c, r, hc_pos, hr_pos, hlo⟩ := hlower
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    have hβ : 0 < α - 1 := sub_pos.mpr hα1
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero) c hc_pos
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp 1 * (r * |t|) ^ (-(α - 1)⁻¹))
    obtain ⟨m, hm, hge⟩ := hlo (max N₀ N₁)
    have hm0 : N₀ ≤ m := le_trans (le_max_left N₀ N₁) hm
    have hm1 : N₁ ≤ m := le_trans (le_max_right N₀ N₁) hm
    have hlt_c : |epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1)| < c := by
      have hdist := hN₁ m hm1
      simpa [Real.dist_eq, sub_zero] using hdist
    set k : ℕ := m + 1
    set kr : ℝ := (k : ℝ)
    have hkr_ge : Real.exp 1 * (r * |t|) ^ (-(α - 1)⁻¹) ≤ kr := by
      have hcast : (N₀ : ℝ) ≤ kr := by dsimp [kr]; exact_mod_cast (by omega : N₀ ≤ k)
      exact le_trans hN₀ hcast
    have hdiv_ge : (r * |t|) ^ (-(α - 1)⁻¹) ≤ kr / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1), mul_comm]
      exact hkr_ge
    have hrpow_ge : (r * |t|)⁻¹ ≤ (kr / Real.exp 1) ^ (α - 1) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (mul_pos hr_pos ht_pos).le (-(α - 1)⁻¹))
        hdiv_ge hβ.le
      rw [← Real.rpow_mul (mul_pos hr_pos ht_pos).le, neg_mul, inv_mul_cancel₀ hβ.ne',
        Real.rpow_neg_one] at h1
      exact h1
    have hbase_ge1 : (1 : ℝ) ≤ (r * |t|) * (kr / Real.exp 1) ^ (α - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hrpow_ge (mul_pos hr_pos ht_pos).le
      rwa [mul_inv_cancel₀ (mul_pos hr_pos ht_pos).ne'] at h1
    have hpow_ge1 : (1 : ℝ) ≤ (r * |t|) ^ k * ((kr / Real.exp 1) ^ k) ^ (α - 1) := by
      have h1 : (1 : ℝ) ≤ ((r * |t|) * (kr / Real.exp 1) ^ (α - 1)) ^ k := one_le_pow₀ hbase_ge1
      rw [mul_pow] at h1
      have h2 : ((kr / Real.exp 1) ^ (α - 1)) ^ k = ((kr / Real.exp 1) ^ k) ^ (α - 1) := by
        have hpos : 0 ≤ kr / Real.exp 1 := div_nonneg (Nat.cast_nonneg k) (Real.exp_pos 1).le
        rw [← Real.rpow_natCast ((kr / Real.exp 1) ^ (α - 1)) k, ← Real.rpow_mul hpos,
          mul_comm (α - 1) (k : ℝ), Real.rpow_mul hpos, Real.rpow_natCast]
      rwa [h2] at h1
    have hfac_ge : ((kr / Real.exp 1) ^ k) ^ (α - 1) ≤ (k.factorial : ℝ) ^ (α - 1) := by
      have h1 : (kr / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
        rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) k), mul_comm]
        exact pow_le_exp_pow_mul_factorial_8A k
      exact Real.rpow_le_rpow
        (pow_nonneg (div_nonneg (Nat.cast_nonneg k) (Real.exp_pos 1).le) k) h1 hβ.le
    have hterm_ge_c : c ≤ |epsteinExpansionCoeff d Λ α k * t ^ k| := by
      rw [abs_mul, abs_pow]
      calc
        c = c * 1 := (mul_one c).symm
        _ ≤ c * ((r * |t|) ^ k * ((kr / Real.exp 1) ^ k) ^ (α - 1)) :=
              mul_le_mul_of_nonneg_left hpow_ge1 hc_pos.le
        _ ≤ c * ((r * |t|) ^ k * (k.factorial : ℝ) ^ (α - 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hfac_ge (pow_nonneg (mul_pos hr_pos ht_pos).le k))
                hc_pos.le
        _ = (c * r ^ k * (k.factorial : ℝ) ^ (α - 1)) * |t| ^ k := by rw [mul_pow]; ring
        _ ≤ |epsteinExpansionCoeff d Λ α k| * |t| ^ k :=
              mul_le_mul_of_nonneg_right hge (pow_nonneg ht_pos.le k)
    linarith

theorem epsteinExpansionCoeff_gevrey_bounds_and_divergence_proof
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ m : ℕ,
      |epsteinExpansionCoeff d Λ α (m + 1)| ≤
        C * R ^ (m + 1) * ((m + 1).factorial : ℝ) ^ (α - 1)) ∧
    (∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ N : ℕ, ∃ m ≥ N,
      c * r ^ (m + 1) * ((m + 1).factorial : ℝ) ^ (α - 1) ≤
        |epsteinExpansionCoeff d Λ α (m + 1)|) ∧
    (∀ t : ℝ, t ≠ 0 →
      ¬ Summable (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))) := by
  have hupper := gevrey_upper_8A d hd Λ α hα1 hα2
  have hlower := gevrey_lower_8A d hd Λ α hα1 hα2
  exact ⟨hupper, hlower, gevrey_div_8A d Λ α hα1 hlower⟩

end FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ m : ℕ,
      |FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1)| ≤
        C * R ^ (m + 1) * ((m + 1).factorial : ℝ) ^ (α - 1)) ∧
    (∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ N : ℕ, ∃ m ≥ N,
      c * r ^ (m + 1) * ((m + 1).factorial : ℝ) ^ (α - 1) ≤
        |FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1)|) ∧
    (∀ t : ℝ, t ≠ 0 →
      ¬ Summable (fun m : ℕ =>
        FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))) := by
  exact FractionalTorusHeatTrace.epsteinExpansionCoeff_gevrey_bounds_and_divergence_proof d hd Λ α hα1 hα2