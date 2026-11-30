-- Prove2me | Definitions.hex_ed.hex_9c.Def_SourceProof_24748d32159379e045f18228
-- name    : SourceProof_24748d32159379e045f18228
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-20T16:06:26.413607+00:00
-- url     : https://prove2.me/theorems/ed9c5ac5-6d8f-407c-b28d-c3369d57dc61
-- title:
--   LevyStochCalc source module: SourceProof_24748d32159379e045f18228
-- statement:
--   The original source theorem `LevyStochCalc.Poisson.markedChaosDegreeC_eq_coeff` comes from the `LevyStochCalc.Poisson.SimpleChaosRefine` module. The staged Lean declaration includes its source proof and dependency references.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_cf.hex_13.Def_LevyStochCalc_Poisson_SimpleChaosRefine_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Refinement of the degree-`s` chaos element of a profile, and its Gram across families

For a finite pairwise disjoint family `B` of regions of finite intensity and a complex profile
`c` constant on each region, the degree-`s` element `D_s(c; B)` is `s!` times the coefficient of
`X ^ s` in the product `∏_k S(λ_k, N(B k); c_k)` of the Charlier generating series of the regions,
`λ_k = ν̂(B k)`. By the Charlier addition formula a product of such series at a common scalar is
the series of the summed rates and counts, and the series at the scalar zero is `1`. Since the
count and the intensity are additive over disjoint regions, `D_s(c; B)` is unchanged, almost
surely, when each region is split into finitely many disjoint regions carrying its value and
regions carrying the value zero are added. Over the concatenation of two families the element
splits binomially, `D_s = ∑_(a + b = s) (s choose a) D_a D_b`.

Any two finite pairwise disjoint families `B`, `B'` of regions of finite intensity have a common
refinement, the points of their union sorted by the region of each family that contains them.
Passing both elements to it turns the Gram on one family into the Gram across families,

  `E[D_s(c; B) D_t(c'; B')] = δ_(s t) s! (∑_(k, l) c_k c'_l ν̂(B k ∩ B' l)) ^ s`,

and, with the conjugate, `E[D_s(c; B) conj D_t(c'; B')] = δ_(s t) s! ⟨c, c'⟩ ^ s` for the pairing
`⟨c, c'⟩ = ∑_(k, l) c_k conj c'_l ν̂(B k ∩ B' l)`. On strips `(a, b] ×ˢ A k`, `(a, b] ×ˢ A' l` the
pairing is `(b − a) ∫ f conj g dν` for the functions `f = ∑_k c_k 𝟙_(A k)`, `g = ∑_l c'_l 𝟙_(A' l)`.

## Main definitions

* `LevyStochCalc.Poisson.regionIndex` — the region of a family containing a point, if any.
* `LevyStochCalc.Poisson.commonRefinement` — the common refinement of two finite families.
* `LevyStochCalc.Poisson.markProfileC` — the function `∑_k c_k 𝟙_(A k)` of a complex profile.

## Main statements

* `LevyStochCalc.Poisson.markedChaosDegreeC_eq_coeff` — `D_s(c; B) = s! [X ^ s] ∏_k S_k`.
* `LevyStochCalc.Poisson.markedChaosDegreeC_append` — the binomial split over the concatenation
  of two families.
* `LevyStochCalc.Poisson.markedChaosDegreeC_ae_eq_of_refine` — invariance under refinement.
* `LevyStochCalc.Poisson.integral_markedChaosDegreeC_mul_cross`,
  `LevyStochCalc.Poisson.integral_markedChaosDegreeC_mul_conj_cross` — the Gram across two
  families of regions.
* `LevyStochCalc.Poisson.integral_markedChaosDegreeC_strip_mul_cross`,
  `LevyStochCalc.Poisson.integral_markedChaosDegreeC_strip_mul_conj_cross` — the same on strips.
* `LevyStochCalc.Poisson.integral_markedChaosDegreeC_strip_mul_conj_markProfileC` — the same
  through the functions of the profiles, `δ_(s t) s! ((b − a) ∫ f conj g dν) ^ s`.
* `LevyStochCalc.Poisson.integral_markedChaosDegree_simpleProfile_mul` — the real Gram of two
  simple mark profiles on different families, `δ_(s t) s! ((b − a) ∫ f g dν) ^ s`.
* `LevyStochCalc.Poisson.markedChaosDegreeC_zero`, `LevyStochCalc.Poisson.markedChaosDegreeC_one`
  — the degree-zero element is `1` and the degree-one element is `∑_k c_k Ñ(B k)`.
-/

open MeasureTheory ProbabilityTheory PowerSeries Finset
open scoped ENNReal NNReal

namespace LevyStochCalc.Poisson

open LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-! ### The degree element as a coefficient of a product of generating series -/


theorem _root_.Prove2MeSourceProof.h_24748d32159379e045f18228 (N : PoissonRandomMeasure P ν) {p : ℕ} (s : ℕ)
    (B : Fin p → Set (ℝ × E)) (c : Fin p → ℂ) (ω : Ω) :
    markedChaosDegreeC N s B c ω = (s.factorial : ℂ) * coeff s (∏ k, charlierSeries
      (referenceIntensity ν (B k)).toReal (N.N ω (B k)).toReal (c k)) := by
  classical
  rw [LevyStochCalc.Poisson.coeff_prod_eq_sum_piAntidiag, Finset.mul_sum, LevyStochCalc.Poisson.markedChaosDegreeC]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs : ∑ k, α k = s := (mem_piAntidiag.1 hα).1
  have hspec : (∏ k, ((α k).factorial : ℂ)) * (Nat.multinomial univ α : ℂ)
      = (s.factorial : ℂ) := by
    have h := Nat.multinomial_spec (univ : Finset (Fin p)) α
    rw [hs] at h
    exact_mod_cast h
  have hne : (∏ k, ((α k).factorial : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun k _ => by exact_mod_cast (α k).factorial_ne_zero
  simp_rw [LevyStochCalc.Probability.coeff_charlierSeries]
  rw [LevyStochCalc.Poisson.poissonChaosProd, Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    ← hspec]
  simp only [LevyStochCalc.Poisson.poissonChaosStep]
  field_simp
/-! ### Refinement -/

/-! ### The common refinement of two families -/

section Refinement

variable {α : Type*}

variable {p q : ℕ} {B : Fin p → Set α} {B' : Fin q → Set α}

end Refinement

/-! ### The Gram across two families -/

/-! ### Complex profiles on mark sets -/

end LevyStochCalc.Poisson


