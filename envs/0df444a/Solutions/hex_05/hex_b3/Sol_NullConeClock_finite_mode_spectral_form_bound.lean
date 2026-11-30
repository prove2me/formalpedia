-- Prove2me | solution 1 for NullConeClock.finite_mode_spectral_form_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:09:31.008973+00:00
-- url     : https://prove2.me/submissions/01ddb61d-36d0-4bd2-9685-63835e41cfbb

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open MeasureTheory Finset

theorem solution {T I H : Type*} [MeasurableSpace T] [Fintype I] [Nonempty I]
    [NormedAddCommGroup H] (μ : Measure T) (ν : T → Measure ℝ)
    (hprob : ∀ t, IsProbabilityMeasure (ν t)) (X : I → H)
    (q c : T → ℝ) (β : I → T → ℝ) (hq : ∀ t, 0 ≤ q t)
    (moment : ∀ t, (∫ x, x ∂(ν t)) = ∑ k, β k t * ‖X k‖^2)
    (hfirst : ∀ t, Integrable (fun x : ℝ => x) (ν t))
    (hexp : ∀ t, Integrable Real.exp (ν t))
    (hA : Integrable (fun t => q t * Real.exp (c t) * (1-c t)) μ)
    (hβ : ∀ k, Integrable (fun t => q t * Real.exp (c t) * β k t) μ)
    (hclock : Integrable (fun t => q t * (∫ x, Real.exp x ∂(ν t))) μ)
    (hpos : ∀ k, 0 < ∫ t, q t * Real.exp (c t) * β k t ∂μ) :
    let w := fun k => ∫ t, q t * Real.exp (c t) * β k t ∂μ
    let A := ∫ t, q t * Real.exp (c t) * (1-c t) ∂μ
    let τ := ∫ t, q t * (∫ x, Real.exp x ∂(ν t)) ∂μ
    A + ∑ k, w k * ‖X k‖^2 ≤ τ ∧
      A + ‖∑ k, X k‖^2 / (∑ k, (w k)⁻¹) ≤ A + ∑ k, w k * ‖X k‖^2 := by
  classical
  intro w A τ
  have tangent (t : T) : Real.exp (c t) * ((1-c t) + ∑ k, β k t * ‖X k‖^2) ≤
      ∫ x, Real.exp x ∂(ν t) := by
    let _ := hprob t
    have point (x : ℝ) : Real.exp (c t) * ((1-c t)+x) ≤ Real.exp x := by
      calc
        _ ≤ Real.exp (c t) * Real.exp (x-c t) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (x-c t)]
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hs := integral_mono (((integrable_const (1-c t)).add (hfirst t)).const_mul (Real.exp (c t)))
      (hexp t) point
    simpa only [integral_const_mul,integral_add' (integrable_const _) (hfirst t),integral_const,
      probReal_univ,one_smul,moment] using hs
  have hprod (k : I) : Integrable (fun t => (q t * Real.exp (c t) * β k t) * ‖X k‖^2) μ :=
    (hβ k).mul_const _
  constructor
  · have integrated := integral_mono (hA.add (integrable_finsetSum univ fun k _ => hprod k)) hclock
        (show ∀ t : T, q t * Real.exp (c t) * (1-c t) +
          (∑ k, (q t * Real.exp (c t) * β k t) * ‖X k‖^2) ≤
          q t * (∫ x, Real.exp x ∂(ν t)) from fun t => by
            have h := mul_le_mul_of_nonneg_left (tangent t) (hq t)
            simpa only [mul_add,Finset.mul_sum, mul_assoc] using h)
    simpa only [integral_add' hA (integrable_finsetSum univ fun k _ => hprod k),
      integral_finsetSum univ (fun k _ => hprod k),integral_mul_const,A,w,τ] using integrated
  · have positive (k : I) : 0 < w k := hpos k
    have hinv : 0 < ∑ k, (w k)⁻¹ := Finset.sum_pos (fun k _ => inv_pos.mpr (positive k)) univ_nonempty
    suffices h : ‖∑ k, X k‖^2 / (∑ k, (w k)⁻¹) ≤ ∑ k, w k * ‖X k‖^2 by linarith
    apply (div_le_iff₀ hinv).mpr
    have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun k => ‖X k‖)
      (f := fun k => (w k)⁻¹) (g := fun k => w k * ‖X k‖^2) univ
      (fun k _ => (inv_pos.mpr (positive k)).le) (fun k _ => mul_nonneg (positive k).le (sq_nonneg _))
      (fun k _ => by rw [← mul_assoc,inv_mul_cancel₀ (positive k).ne',one_mul])
    have hnorm := norm_sum_le univ X
    calc
      _ ≤ (∑ k, ‖X k‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ _ := by simpa only [mul_comm] using cs
