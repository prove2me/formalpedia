-- Prove2me | solution 1 for bessel_energy_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:45.395885+00:00
-- url     : https://prove2.me/submissions/6a9729ca-0e52-4e3a-b347-82212bc1a303

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} {n : ℤ} {f f' : ℝ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : HasDerivAt f (f' ρ) ρ)
    (hf' : HasDerivAt f' (-(f' ρ) / ρ - ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (ρ : ℂ) ^ 2) * f ρ) ρ) :
    HasDerivAt (fun r : ℝ => r * (‖f' r + f r / (2 * r)‖ ^ 2 + k ^ 2 * ‖f r‖ ^ 2))
      (((n : ℝ) ^ 2 - 1 / 4) / ρ *
        (star (f ρ) * (f' ρ + f ρ / (2 * ρ)) + star (f' ρ + f ρ / (2 * ρ)) * f ρ)).re ρ := by
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 ρ := hasDerivAt_id ρ |>.ofReal_comp
  have hg : HasDerivAt (fun r : ℝ => f' r + f r / (2 * r))
      ((-(f' ρ) / ρ - ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (ρ : ℂ) ^ 2) * f ρ) +
        (f' ρ * (2 * ρ) - f ρ * (2 * 1)) / (2 * ρ) ^ 2) ρ :=
    hf'.add (hf.div (hr.const_mul 2) (by simpa using hρ0))
  have hP := hr.mul ((hg.star.mul hg).add ((hf.star.mul hf).const_mul ((k : ℂ) ^ 2)))
  have hE := (Complex.reCLM.hasFDerivAt (x := _)).comp_hasDerivAt ρ hP
  refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivAt f₂ d₂ x) =>
    (by subst ef; subst ed; exact h : HasDerivAt f₁ d₁ x)) ?_ ?_ hE
  · funext r
    simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, Complex.reCLM_apply]
    rw [show star (f' r + f r / (2 * r)) = conj (f' r + f r / (2 * r)) from rfl,
      show star (f r) = conj (f r) from rfl, Complex.conj_mul', Complex.conj_mul']
    norm_cast
  · simp only [Complex.reCLM_apply, Pi.mul_apply, Pi.add_apply]
    congr 1
    simp only [star_add, star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal, map_ofNat, star_neg, star_sub, map_pow, map_intCast, map_one]
    push_cast
    simp only [map_mul, Complex.conj_ofReal, map_ofNat]
    field_simp
    ring
