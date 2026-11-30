-- Prove2me | solution 1 for GlobalTheory.HybridLargeSieve.hybrid_large_sieve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:01:58.215347+00:00
-- url     : https://prove2.me/submissions/9027d5ca-09e6-4fef-aa3f-bb9202b50a40

import Mathlib
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralNormSqLp
import Definitions.hex_23.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultiplicativeLargeSieveStatement
import Definitions.hex_35.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HybridLargeSieve
import Theorems.hex_49.hex_90.Thm_GlobalTheory_HybridLargeSieve_sum_integral_le
import Theorems.hex_b4.hex_f5.Thm_GlobalTheory_HybridLargeSieve_kernel_integral
import Theorems.hex_71.hex_b6.Thm_GlobalTheory_HybridLargeSieve_window
import Theorems.hex_b5.hex_7b.Thm_GlobalTheory_GallagherLemma_gallagher
import Theorems.hex_b5.hex_c8.Thm_GlobalTheory_Square_IsAwayUnit_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
namespace GlobalTheory.HybridLargeSieve
private theorem sum_finsum_primitive_eq_sum_sigma (Q : ℕ) (g : (q : ℕ) → DirichletCharacter ℂ (q + 1) → ℝ) :
    ∑ q ∈ Finset.range Q, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive}, g q χ =
      ∑ p ∈ (Finset.range Q).sigma
        (fun q => (Set.toFinite {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive}).toFinset),
        g p.1 p.2 := by
  rw [Finset.sum_sigma]
  exact Finset.sum_congr rfl (fun q _ => finsum_mem_eq_finite_toFinset_sum _ _)
private theorem measurable_sum_filter_Icc_window (N : ℕ) (c : ℕ → ℂ) (δ : ℝ) :
    Measurable (fun x : ℝ => ∑ n ∈ (Finset.Icc 1 N).filter
      (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x * Real.exp δ), c n) := by
  have e : (fun x : ℝ => ∑ n ∈ (Finset.Icc 1 N).filter
      (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x * Real.exp δ), c n) =
      fun x : ℝ => ∑ n ∈ Finset.Icc 1 N, if x < n ∧ (n : ℝ) ≤ x * Real.exp δ then c n else 0 := by
    funext x
    rw [Finset.sum_filter]
  rw [e]
  refine Finset.measurable_sum _ (fun n _ => Measurable.ite ?_ measurable_const measurable_const)
  exact (measurableSet_lt measurable_id measurable_const).inter
    (measurableSet_le measurable_const (measurable_id.mul measurable_const))
end GlobalTheory.HybridLargeSieve
end

set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.HybridLargeSieve
namespace GlobalTheory.HybridLargeSieve
theorem _root_.solution : ∃ C : ℝ, 0 < C ∧ ∀ (Q N : ℕ) (a : ℕ → ℂ) (T : ℝ), 1 ≤ Q → 1 ≤ T →
    ∑ q ∈ Finset.range Q, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
      (∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod (q + 1)) * (n : ℂ) ^ (-(t * I))‖ ^ 2) ≤
      C * ∑ n ∈ Finset.Icc 1 N, ((Q : ℝ) ^ 2 * T + n) * ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hGal⟩ := GlobalTheory.GallagherLemma.gallagher
  refine ⟨16 * C, by positivity, fun Q N a T hQ hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hδ0 : 0 ≤ 1 / T := by positivity
  let W : (Σ q : ℕ, DirichletCharacter ℂ (q + 1)) → ℝ → ℂ := fun p x =>
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x * Real.exp (1 / T)),
      a n * p.2 (n : ZMod (p.1 + 1))
  let c : ℕ → ℝ := fun n => ((Q : ℝ) ^ 2 + 8 * (2 * n / T + 1)) * ‖a n‖ ^ 2
  let K : ℕ → ℝ → ℝ := fun n x => if x < n ∧ (n : ℝ) ≤ x * Real.exp (1 / T) then 1 / x else 0
  have hKint : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (K n) (Set.Ioi 0) ∧ ∫ x in Set.Ioi (0 : ℝ), K n x = 1 / T := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    exact kernel_integral n (1 / T) hn0 hδ0
  have hGint : Integrable (fun x => ∑ n ∈ Finset.Icc 1 N, c n * K n x)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrable_finsetSum _ (fun n hn => (hKint n hn).1.const_mul (c n))
  have hstep1 : ∑ q ∈ Finset.range Q, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
      (∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod (q + 1)) * (n : ℂ) ^ (-(t * I))‖ ^ 2) ≤
      C * T ^ 2 * ∑ p ∈ (Finset.range Q).sigma
        (fun q => (Set.toFinite {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive}).toFinset),
        ∫ x in Set.Ioi (0 : ℝ), ‖W p x‖ ^ 2 / x := by
    refine (sum_finsum_primitive_eq_sum_sigma Q _).trans_le ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => hGal N (fun n => a n * p.2 (n : ZMod (p.1 + 1))) T hT)
  have hstep2 : ∑ p ∈ (Finset.range Q).sigma
        (fun q => (Set.toFinite {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive}).toFinset),
        ∫ x in Set.Ioi (0 : ℝ), ‖W p x‖ ^ 2 / x ≤
      ∫ x in Set.Ioi (0 : ℝ), ∑ n ∈ Finset.Icc 1 N, c n * K n x := by
    refine sum_integral_le _ _ (fun p x => ‖W p x‖ ^ 2 / x) _
      (fun p => (((measurable_sum_filter_Icc_window N (fun n => a n * p.2 (n : ZMod (p.1 + 1))) (1 / T)).norm.pow_const
        2).div measurable_id).aestronglyMeasurable) ?_ hGint ?_
    · exact (ae_restrict_iff' measurableSet_Ioi).2
        (Filter.Eventually.of_forall (fun x hx p => div_nonneg (by positivity) (le_of_lt hx)))
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun x hx => ?_))
      have hx0 : 0 < x := hx
      have e := sum_finsum_primitive_eq_sum_sigma Q (fun q (χ : DirichletCharacter ℂ (q + 1)) =>
        ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x * Real.exp (1 / T)),
          a n * χ (n : ZMod (q + 1))‖ ^ 2)
      have e2 : ∑ p ∈ (Finset.range Q).sigma
          (fun q => (Set.toFinite {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive}).toFinset),
          ‖W p x‖ ^ 2 = _ := e.symm
      rw [← Finset.sum_div, e2]
      refine (div_le_div_of_nonneg_right (window Q N a T x hQ hT hx0) hx0.le).trans (le_of_eq ?_)
      rw [Finset.sum_div, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      simp only [c, K]
      split_ifs <;> ring
  have hstep3 : ∫ x in Set.Ioi (0 : ℝ), ∑ n ∈ Finset.Icc 1 N, c n * K n x =
      ∑ n ∈ Finset.Icc 1 N, c n * (1 / T) := by
    rw [integral_finsetSum _ (fun n hn => (hKint n hn).1.const_mul (c n))]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [integral_const_mul, (hKint n hn).2]
  have hstep4 : C * T ^ 2 * ∑ n ∈ Finset.Icc 1 N, c n * (1 / T) ≤
      16 * C * ∑ n ∈ Finset.Icc 1 N, ((Q : ℝ) ^ 2 * T + n) * ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hQ)
    have e : C * T ^ 2 * (c n * (1 / T)) = C * ((T * Q ^ 2 + 16 * n + 8 * T) * ‖a n‖ ^ 2) := by
      simp only [c]
      field_simp
      ring
    rw [e]
    have h1 : T * (Q : ℝ) ^ 2 + 16 * n + 8 * T ≤ 16 * ((Q : ℝ) ^ 2 * T + n) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a n‖)) hC.le
    linarith
  calc _ ≤ _ := hstep1
    _ ≤ C * T ^ 2 * ∫ x in Set.Ioi (0 : ℝ), ∑ n ∈ Finset.Icc 1 N, c n * K n x :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = C * T ^ 2 * ∑ n ∈ Finset.Icc 1 N, c n * (1 / T) := by rw [hstep3]
    _ ≤ _ := hstep4
end GlobalTheory.HybridLargeSieve
