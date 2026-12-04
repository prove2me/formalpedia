-- Prove2me | solution 1 for complexRatioIdentifiesNormalisedDiscountedPotentialV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:53:56.970025+00:00
-- url     : https://prove2.me/submissions/e43bd8a9-a716-4dc1-bd75-50159d4b2a40

import Mathlib
import Theorems.hex_bf.hex_89.Thm_ratioLaplaceLawEqualsNormalisedDiscountedBivariatePotentialV1
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (mu U : Measure (ℝ × ℝ)) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (q : ℝ) (hq : 0 < q)
    (kappa : ℂ → ℂ → ℂ)
    (hReal : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      let k := kappa (↑a : ℂ) (↑b : ℂ)
      k = (↑k.re : ℂ) ∧ 0 ≤ k.re)
    (hNZ : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → kappa (↑(q+a) : ℂ) (↑b : ℂ) ≠ 0)
    (hU : ∀ a b : ℝ, 0 < a → 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U) =
        (ENNReal.ofReal (kappa (↑a : ℂ) (↑b : ℂ)).re)⁻¹)
    (hRatio : ∀ a b : ℝ, 0 < a → 0 < b →
      (∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂mu) =
        kappa (↑q : ℂ) 0 / kappa (↑(q+a) : ℂ) (↑b : ℂ)) :
    mu = ENNReal.ofReal (kappa (↑q : ℂ) 0).re •
      U.withDensity (fun z => ENNReal.ofReal (Real.exp (-q*z.1))) := by
  let k (a b : ℝ) := (kappa (↑a : ℂ) (↑b : ℂ)).re
  have hPos (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < k (q+a) b := by
    obtain ⟨hR,hN⟩ := hReal (q+a) b (add_nonneg hq.le ha) hb
    refine lt_of_le_of_ne hN ?_
    intro he
    have he' : (kappa (↑(q+a) : ℂ) (↑b : ℂ)).re = 0 := he.symm
    exact hNZ a b ha hb (hR.trans (by rw [he',Complex.ofReal_zero]))
  have hqPos : 0 < k q 0 := by simpa using hPos 0 0 (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  change mu = ENNReal.ofReal (k q 0) • U.withDensity _
  apply ratioLaplaceLawEqualsNormalisedDiscountedBivariatePotentialV1 mu U hmu q hq k hqPos hU
  intro a b ha hb
  let f (z : ℝ × ℝ) := Real.exp (-a*z.1-b*z.2)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hf0 : ∀ᵐ z ∂mu, 0 ≤ f z := Eventually.of_forall (fun _ => Real.exp_nonneg _)
  have hfI : Integrable f mu := by
    apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    filter_upwards [hmu] with z hz
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    linarith [mul_nonneg ha.le hz.1,mul_nonneg hb.le hz.2]
  have hCast : (∫ z, (↑(f z) : ℂ) ∂mu) =
      ∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂mu := by
    apply integral_congr_ae
    filter_upwards [] with z
    unfold f
    rw [Complex.ofReal_exp]
    push_cast
    ring
  rw [hRatio a b ha hb,integral_complex_ofReal] at hCast
  have hn : kappa (↑q : ℂ) 0 = (↑(k q 0) : ℂ) := by
    simpa [k] using (hReal q 0 hq.le (le_refl (0 : ℝ))).1
  have hd : kappa (↑(q+a) : ℂ) (↑b : ℂ) = (↑(k (q+a) b) : ℂ) :=
    (hReal (q+a) b (add_nonneg hq.le ha.le) hb.le).1
  rw [hn,hd,← Complex.ofReal_div] at hCast
  have hR : (∫ z, f z ∂mu) = k q 0 / k (q+a) b := Complex.ofReal_injective hCast
  change (∫⁻ z, ENNReal.ofReal (f z) ∂mu) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hfI hf0,hR,
    ENNReal.ofReal_div_of_pos (hPos a b ha.le hb.le),div_eq_mul_inv]
