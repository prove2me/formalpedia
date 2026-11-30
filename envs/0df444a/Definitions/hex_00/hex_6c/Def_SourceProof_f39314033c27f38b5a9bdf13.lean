-- Prove2me | Definitions.hex_00.hex_6c.Def_SourceProof_f39314033c27f38b5a9bdf13
-- name    : SourceProof_f39314033c27f38b5a9bdf13
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-21T08:40:14.358176+00:00
-- url     : https://prove2.me/theorems/006c883b-ee1a-4f48-853b-a4ca3e5c4361
-- title:
--   LevyStochCalc source proof: LevyStochCalc.Ito.JumpFormula.setIntegral_splitDrift_dictionary_mixed
-- statement:
--   Auxiliary theorem proved in the original LevyStochCalc source. Its proof and dependencies are retained verbatim from the certified extraction.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_fe.hex_5f.Def_LevyStochCalc_Ito_JumpFormulaMixedDictionary_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The split-drift dictionary for the mixed integrands

Splitting a finite-activity jump diffusion into a continuous Itô part and a pathwise jump sum
replaces the drift `μ` by `μ` minus the compensator `∫_A γ dν` of the jumps, while the pathwise
jump sum contributes the intensity integral of the jump increment. Read with the derivatives of
the state function at a state `y` and the coefficients at a state `x`, the two presentations of
the drift differ by the first-order term `∑ᵢ ∂ᵢu(s, y) ∫_A γᵢ(s, x) dν`, which the compensator
subtracted from the drift supplies exactly.

The statements below are the mixed forms of the drift reconciliation, of the split-drift
dictionary in the coordinates with a time coordinate prepended, and of the Itô–Lévy identity
assembled from them; the assembled identity carries the compensator-drift term over the mark set
carrying the jump coefficient. At `y = x` they are the statements of
`LevyStochCalc.Ito.JumpFormulaFiniteActivity`.

## Main statements

* `LevyStochCalc.Ito.JumpFormula.setIntegral_mixedFirstOrder_eq`,
  `LevyStochCalc.Ito.JumpFormula.setIntegral_mixedCompensatorDriftIntegrand_eq_sub` — the mark
  integral of the mixed compensator-drift integrand as the mark integral of the mixed jump
  increment minus the first-order term.
* `LevyStochCalc.Ito.JumpFormula.setIntegral_mixedCompensatorDrift_eq_sub`,
  `LevyStochCalc.Ito.JumpFormula.setIntegral_firstOrder_add_mixedCompensatorDrift` — the drift
  reconciliation over a time window for the mixed integrands.
* `LevyStochCalc.Ito.JumpFormula.mixedDriftIntegrand_dictionary`,
  `LevyStochCalc.Ito.JumpFormula.splitDriftIntegrand_dictionary_mixed` — the non-stochastic
  integrands of Itô's formula in the prepended coordinates, with the derivatives at one state
  and the coefficients at another, as the mixed drift integrand and as the mixed drift integrand
  minus the first-order term.
* `LevyStochCalc.Ito.JumpFormula.splitDrift_pointwise_mixed`,
  `LevyStochCalc.Ito.JumpFormula.setIntegral_splitDrift_dictionary_mixed` — the same taken
  against a unit time drift, the drift with the jump compensator subtracted and a diffusion
  matrix whose time row vanishes, pointwise and integrated over a window.
* `LevyStochCalc.Ito.JumpFormula.itoLevy_of_splitDrift_and_jumpSum_mixed`,
  `LevyStochCalc.Ito.JumpFormula.itoLevy_of_splitDrift_and_jumpSum_mixed_of_support` — the
  Itô–Lévy identity for the mixed integrands from the split-drift identity and the jump-sum
  identity, with the compensator-drift term over the mark set and, for a jump coefficient
  carried by that set, over the whole mark space.

## References

* Applebaum, *Lévy Processes and Stochastic Calculus*, 2009, Theorem 4.4.7, §6.2.
* Ikeda–Watanabe, *SDEs and Diffusion Processes*, 1989, §II.5, §IV.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Ito.JumpFormula

universe v

section MixedDriftReconciliation

variable {n : ℕ} {E : Type v} [MeasurableSpace E] {ν : Measure E}
  {u : ℝ → (Fin n → ℝ) → ℝ} {γ : ℝ → (Fin n → ℝ) → E → (Fin n → ℝ)}

end MixedDriftReconciliation

section MixedSplitDrift

variable {n d : ℕ} {E : Type v} [MeasurableSpace E] {ν : Measure E}
  {u : ℝ → (Fin n → ℝ) → ℝ} {f : (Fin (n + 1) → ℝ) → ℝ}
  {f' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
  {f'' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ}


theorem _root_.Prove2MeSourceProof.h_f39314033c27f38b5a9bdf13 (hfu : ∀ z, f z = timeAugFun u z)
    (hf : ∀ z, HasFDerivAt f (f' z) z) (hf' : ∀ z, HasFDerivAt f' (f'' z) z)
    (coeffs : LevyStochCalc.Ito.Setting.JumpDiffusionCoeffs n d E) (A : Set E) (T : ℝ)
    (y x : ℝ → Fin n → ℝ) (b : Fin (n + 1) → ℝ → ℝ) (K : Fin (n + 1) → Fin d → ℝ → ℝ)
    (hb0 : ∀ s : ℝ, b 0 s = 1)
    (hbs : ∀ (q : Fin n) (s : ℝ),
      b q.succ s = coeffs.μ s (x s) q - ∫ e in A, coeffs.γ s (x s) e q ∂ν)
    (hK0 : ∀ (j : Fin d) (s : ℝ), K 0 j s = 0)
    (hKs : ∀ (p : Fin n) (j : Fin d) (s : ℝ), K p.succ j s = coeffs.σ s (x s) p j)
    (hD : ∀ p : Fin (n + 1), IntegrableOn
      (fun s => coordDeriv f' p (Fin.cons s (y s)) * b p s) (Set.Ioc (0 : ℝ) T) volume)
    (hQ : ∀ p q : Fin (n + 1), IntegrableOn
      (fun s => coordDeriv₂ f'' p q (Fin.cons s (y s)) * ∑ j : Fin d, K p j s * K q j s)
      (Set.Ioc (0 : ℝ) T) volume) :
    (∑ p : Fin (n + 1), ∫ s in Set.Ioc (0 : ℝ) T,
          coordDeriv f' p (Fin.cons s (y s)) * b p s ∂volume)
        + 1 / 2 * ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), ∫ s in Set.Ioc (0 : ℝ) T,
            coordDeriv₂ f'' p q (Fin.cons s (y s))
              * ∑ j : Fin d, K p j s * K q j s ∂volume
      = ∫ s in Set.Ioc (0 : ℝ) T,
          (mixedDriftIntegrand u coeffs s (y s) (x s)
            - ∑ i : Fin n, gradient u s (y s) i
                * ∫ e in A, coeffs.γ s (x s) e i ∂ν) ∂volume := by
  have hQint : ∀ p : Fin (n + 1), IntegrableOn
      (fun s => ∑ q : Fin (n + 1),
        LevyStochCalc.coordDeriv₂ f'' p q (Fin.cons s (y s)) * ∑ j : Fin d, K p j s * K q j s)
      (Set.Ioc (0 : ℝ) T) volume :=
    fun p => integrable_finsetSum _ fun q _ => hQ p q
  have hDsum : (∑ p : Fin (n + 1), ∫ s in Set.Ioc (0 : ℝ) T,
        LevyStochCalc.coordDeriv f' p (Fin.cons s (y s)) * b p s ∂volume)
      = ∫ s in Set.Ioc (0 : ℝ) T,
          (∑ p : Fin (n + 1), LevyStochCalc.coordDeriv f' p (Fin.cons s (y s)) * b p s) ∂volume :=
    (integral_finsetSum _ fun p _ => hD p).symm
  have hQsum : (∑ p : Fin (n + 1), ∑ q : Fin (n + 1), ∫ s in Set.Ioc (0 : ℝ) T,
        LevyStochCalc.coordDeriv₂ f'' p q (Fin.cons s (y s))
          * ∑ j : Fin d, K p j s * K q j s ∂volume)
      = ∫ s in Set.Ioc (0 : ℝ) T, (∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
          LevyStochCalc.coordDeriv₂ f'' p q (Fin.cons s (y s))
            * ∑ j : Fin d, K p j s * K q j s) ∂volume := by
    have hstep : (∑ p : Fin (n + 1), ∑ q : Fin (n + 1), ∫ s in Set.Ioc (0 : ℝ) T,
          LevyStochCalc.coordDeriv₂ f'' p q (Fin.cons s (y s))
            * ∑ j : Fin d, K p j s * K q j s ∂volume)
        = ∑ p : Fin (n + 1), ∫ s in Set.Ioc (0 : ℝ) T, (∑ q : Fin (n + 1),
            LevyStochCalc.coordDeriv₂ f'' p q (Fin.cons s (y s))
              * ∑ j : Fin d, K p j s * K q j s) ∂volume :=
      Finset.sum_congr rfl fun p _ => (integral_finsetSum _ fun q _ => hQ p q).symm
    rw [hstep]
    exact (integral_finsetSum _ fun p _ => hQint p).symm
  have hDint : IntegrableOn (fun s => ∑ p : Fin (n + 1),
      LevyStochCalc.coordDeriv f' p (Fin.cons s (y s)) * b p s) (Set.Ioc (0 : ℝ) T) volume :=
    integrable_finsetSum _ fun p _ => hD p
  have hQtot : IntegrableOn (fun s => 1 / 2 * ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      LevyStochCalc.coordDeriv₂ f'' p q (Fin.cons s (y s)) * ∑ j : Fin d, K p j s * K q j s)
      (Set.Ioc (0 : ℝ) T) volume :=
    (integrable_finsetSum _ fun p _ => hQint p).const_mul _
  rw [hDsum, hQsum, ← integral_const_mul, ← integral_add hDint hQtot]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  exact LevyStochCalc.Ito.JumpFormula.splitDrift_pointwise_mixed hfu hf hf' coeffs A s (y s) (x s) (fun p => b p s)
    (fun p j => K p j s) (hb0 s) (fun q => hbs q s) (fun j => hK0 j s)
    (fun p j => hKs p j s)
end MixedSplitDrift

section MixedAssembly

variable {n d : ℕ} {E : Type v} [MeasurableSpace E] {ν : Measure E}
  {u : ℝ → (Fin n → ℝ) → ℝ} {coeffs : LevyStochCalc.Ito.Setting.JumpDiffusionCoeffs n d E}

end MixedAssembly

end LevyStochCalc.Ito.JumpFormula


