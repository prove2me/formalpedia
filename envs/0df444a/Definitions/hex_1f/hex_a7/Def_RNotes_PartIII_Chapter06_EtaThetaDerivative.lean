-- Prove2me | Definitions.hex_1f.hex_a7.Def_RNotes_PartIII_Chapter06_EtaThetaDerivative
-- name    : RNotes_PartIII_Chapter06_EtaThetaDerivative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:19:10.499589+00:00
-- url     : https://prove2.me/theorems/1fa71a46-5bd9-5715-a0c7-b11973c8fff1
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaThetaDerivative
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaThetaDerivative` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaThetaDerivative of the rnote repository at 0b235231.

import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! A cached Mathlib-only leaf toward Dedekind eta's S transformation.
It proves the transformation of a normalized theta derivative without
assuming an eta transformation or an Euler/theta product identity. -/

namespace RNotes.PartIII.Chapter06.EtaThetaDerivative
open Complex

noncomputable def halfPeriod (τ : ℂ) : ℂ := (τ + 1) / 2

noncomputable def derivativeKernel (τ : ℂ) : ℂ :=
  exp ((Real.pi : ℂ) * I * τ / 4) * jacobiTheta₂' (halfPeriod τ) τ

/-- The theta function vanishes at its odd half-period, including the
totalized lower-half-plane values. -/
theorem theta_halfPeriod_eq_zero (τ : ℂ) : jacobiTheta₂ (halfPeriod τ) τ = 0 := by
  have hp := jacobiTheta₂_add_left (halfPeriod τ - 1) τ
  have hq := jacobiTheta₂_add_left' (-halfPeriod τ) τ
  have ha : -halfPeriod τ + τ = halfPeriod τ - 1 := by unfold halfPeriod; ring
  have hb : -(Real.pi : ℂ) * I * (τ + 2 * -halfPeriod τ) = (Real.pi : ℂ) * I := by
    unfold halfPeriod
    ring
  rw [ha, hb, Complex.exp_pi_mul_I, jacobiTheta₂_neg_left] at hq
  simp only [sub_add_cancel] at hp
  rw [← hp] at hq
  linear_combination (1/2 : ℂ) * hq

/-- Reflection of the derivative about one half. -/
theorem theta_derivative_one_sub (w τ : ℂ) :
    jacobiTheta₂' (1 - w) τ = -jacobiTheta₂' w τ := by
  rw [show 1 - w = -w + 1 by ring, jacobiTheta₂'_add_left, jacobiTheta₂'_neg_left]

/-- The derivative at the odd half-period transforms with weight 3/2.
No product formula or eta modularity is a premise. -/
theorem derivativeKernel_S {τ : ℂ} (hτ : 0 < τ.im) :
    derivativeKernel (-1 / τ) = ((-I * τ) ^ (1 / 2 : ℂ)) ^ 3 * derivativeKernel τ := by
  have ht0 : τ ≠ 0 := by intro h; simpa [h] using hτ
  have hs0 : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    apply Complex.cpow_ne_zero_iff.mpr
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) ht0)
  have hs2 : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
    simpa [one_div] using Complex.cpow_nat_inv_pow (-I * τ) (n := 2) (by decide)
  have hu : halfPeriod τ / τ = 1 - halfPeriod (-1 / τ) := by
    unfold halfPeriod
    field_simp
    ring
  have htheta : jacobiTheta₂ (halfPeriod τ / τ) (-1 / τ) = 0 := by
    rw [hu, show 1 - halfPeriod (-1 / τ) = -halfPeriod (-1 / τ) + 1 by ring,
      jacobiTheta₂_add_left, jacobiTheta₂_neg_left, theta_halfPeriod_eq_zero]
  have hd := jacobiTheta₂'_functional_equation (halfPeriod τ) τ
  rw [htheta, mul_zero, sub_zero, hu, theta_derivative_one_sub] at hd
  have he : exp ((Real.pi : ℂ) * I * τ / 4) *
      exp (-(Real.pi : ℂ) * I * halfPeriod τ ^ 2 / τ) =
        -I * exp ((Real.pi : ℂ) * I * (-1 / τ) / 4) := by
    rw [← Complex.exp_add]
    have hexp : (Real.pi : ℂ) * I * τ / 4 + -(Real.pi : ℂ) * I * halfPeriod τ ^ 2 / τ =
        -(Real.pi : ℂ) / 2 * I + (Real.pi : ℂ) * I * (-1 / τ) / 4 := by
      unfold halfPeriod
      field_simp
      ring
    rw [hexp, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]
  have hd' : (-I * τ) ^ (1 / 2 : ℂ) * τ * jacobiTheta₂' (halfPeriod τ) τ =
      -exp (-(Real.pi : ℂ) * I * halfPeriod τ ^ 2 / τ) *
        jacobiTheta₂' (halfPeriod (-1 / τ)) (-1 / τ) := by
    rw [hd]
    field_simp
  unfold derivativeKernel
  calc
    _ = I * (exp ((Real.pi : ℂ) * I * τ / 4) *
        exp (-(Real.pi : ℂ) * I * halfPeriod τ ^ 2 / τ)) *
          jacobiTheta₂' (halfPeriod (-1 / τ)) (-1 / τ) := by
      rw [he]
      simp [← mul_assoc, Complex.I_sq]
    _ = -I * (-I * τ) ^ (1 / 2 : ℂ) * τ *
        (exp ((Real.pi : ℂ) * I * τ / 4) * jacobiTheta₂' (halfPeriod τ) τ) := by
      linear_combination I * exp ((Real.pi : ℂ) * I * τ / 4) * hd'
    _ = _ := by
      rw [pow_succ, hs2]
      ring


end RNotes.PartIII.Chapter06.EtaThetaDerivative


