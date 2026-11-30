-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.bivariateJumpExponentSecondDifferenceV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:16:00.890203+00:00
-- url     : https://prove2.me/submissions/83e178cf-1101-4795-9393-5f5bd3dc4f57

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
open MeasureTheory
open scoped NNReal
set_option autoImplicit false

/-- A symmetric second difference of a finite-variation joint Lévy exponent
eliminates its linear drift and identifies weighted jump transforms. -/
theorem solution (mu nu : Measure (NNReal × Real))
    (d e : Real × Real)
    (hmu : ∀ v t : Real, Integrable (fun z : NNReal × Real =>
      Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) mu)
    (hnu : ∀ v t : Real, Integrable (fun z : NNReal × Real =>
      Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) nu)
    (heq : ∀ v t : Real,
      Complex.I * (↑(v*d.1+t*d.2) : Complex) +
        (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂mu) =
      Complex.I * (↑(v*e.1+t*e.2) : Complex) +
        (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂nu))
    (v t a b : Real) :
    let F := fun v t (z : NNReal × Real) =>
      Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex))
    (∫ z, F v t z * (2 - F a b z - F (-a) (-b) z) ∂mu) =
      ∫ z, F v t z * (2 - F a b z - F (-a) (-b) z) ∂nu := by
  dsimp only
  let F := fun v t (z : NNReal × Real) =>
    Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex))
  let J := fun v t z => F v t z - 1
  have hmul (v t a b : Real) (z : NNReal × Real) :
      F (v+a) (t+b) z = F v t z * F a b z := by
    dsimp [F]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hkernel (z : NNReal × Real) :
      F v t z * (2 - F a b z - F (-a) (-b) z) =
      2 * J v t z - J (v+a) (t+b) z - J (v-a) (t-b) z := by
    have h := hmul v t (-a) (-b) z
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h
    simp only [J, hmul, h]
    ring
  have hrewrite (m : Measure (NNReal × Real))
      (hm : ∀ v t, Integrable (J v t) m) :
      (∫ z, F v t z * (2 - F a b z - F (-a) (-b) z) ∂m) =
        2 * (∫ z, J v t z ∂m) - (∫ z, J (v+a) (t+b) z ∂m) -
          (∫ z, J (v-a) (t-b) z ∂m) := by
    calc
      _ = ∫ z, 2 * J v t z - J (v+a) (t+b) z - J (v-a) (t-b) z ∂m :=
        integral_congr_ae (Filter.Eventually.of_forall hkernel)
      _ = _ := by
        have h₁ : Integrable (fun z => 2 * J v t z) m := (hm v t).const_mul 2
        have h₂ : Integrable (fun z => 2 * J v t z - J (v+a) (t+b) z) m :=
          h₁.sub (hm (v+a) (t+b))
        rw [integral_sub h₂ (hm (v-a) (t-b)),
          integral_sub h₁ (hm (v+a) (t+b)), integral_const_mul]
  change (∫ z, F v t z * (2 - F a b z - F (-a) (-b) z) ∂mu) = _
  rw [hrewrite mu hmu, hrewrite nu hnu]
  have h0 := heq v t
  have hplus := heq (v+a) (t+b)
  have hminus := heq (v-a) (t-b)
  change Complex.I * (↑(v*d.1+t*d.2) : Complex) + (∫ z, J v t z ∂mu) =
    Complex.I * (↑(v*e.1+t*e.2) : Complex) + (∫ z, J v t z ∂nu) at h0
  change Complex.I * (↑((v+a)*d.1+(t+b)*d.2) : Complex) +
    (∫ z, J (v+a) (t+b) z ∂mu) =
    Complex.I * (↑((v+a)*e.1+(t+b)*e.2) : Complex) +
      (∫ z, J (v+a) (t+b) z ∂nu) at hplus
  change Complex.I * (↑((v-a)*d.1+(t-b)*d.2) : Complex) +
    (∫ z, J (v-a) (t-b) z ∂mu) =
    Complex.I * (↑((v-a)*e.1+(t-b)*e.2) : Complex) +
      (∫ z, J (v-a) (t-b) z ∂nu) at hminus
  push_cast at h0 hplus hminus
  linear_combination 2*h0 - hplus - hminus
