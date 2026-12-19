-- Prove2me | solution 1 for PrimeGap186.trial_fragment_single_band_balance
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:28:14.950478+00:00
-- url     : https://prove2.me/submissions/596bd1d6-edc4-48e6-b08c-3c0f63731f02

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_e3.hex_ee.Thm_PrimeGap186_insert_background
import Theorems.hex_5a.hex_91.Thm_PrimeGap186_band_insertion_length
import Theorems.hex_ff.hex_52.Thm_PrimeGap186_trial_restricted_band_decomposition
open MeasureTheory Set PrimeGap186
open scoped ENNReal
private lemma length_arith (l u h k x t : ℝ) (hl : 0 < l) (hu : l ≤ u) (hh : 0 < h) :
    max (min k (max (x - t/h) 0) - l/h) 0 -
      max (min k (max (x - t/h) 0) - u/h) 0 =
    max (min (min u (k*h)) (x*h - t) - l) 0 / h := by
  apply (eq_div_iff hh.ne').mpr
  rw [sub_mul, max_mul_of_nonneg _ _ hh.le, max_mul_of_nonneg _ _ hh.le,
      sub_mul,sub_mul,div_mul_cancel₀ _ hh.ne',div_mul_cancel₀ _ hh.ne',
      min_mul_of_nonneg _ _ hh.le, max_mul_of_nonneg _ _ hh.le,sub_mul,div_mul_cancel₀ _ hh.ne',
      zero_mul]
  rw [min_assoc]
  generalize k*h = c
  generalize x*h-t = v
  by_cases hv : v ≤ 0
  · rw [max_eq_right hv, max_eq_right (by linarith [min_le_right c (0:ℝ)] : min c 0 - l ≤ 0),
        max_eq_right (by linarith [min_le_right c (0:ℝ)] : min c 0 - u ≤ 0),
        max_eq_right (by linarith [min_le_right c v, min_le_right u (min c v)] :
          min u (min c v) - l ≤ 0),sub_zero]
  · rw [max_eq_left (le_of_not_ge hv)]
    rcases le_total u (min c v) with e|e
    · rw [min_eq_left e, max_eq_left (sub_nonneg.mpr (hu.trans e)),
          max_eq_left (sub_nonneg.mpr e), max_eq_left (sub_nonneg.mpr hu)]
      ring
    · rw [min_eq_right e,max_eq_right (sub_nonpos.mpr e),sub_zero]

private lemma tail_diff (a : FiniteMeasure ℝ) (l u : ℝ) (h : l ≤ u) :
    ((a:Measure ℝ) (Ioi l)).toReal - ((a:Measure ℝ) (Ioi u)).toReal =
    ((a:Measure ℝ) (Ioc l u)).toReal := by
  have E : Ioi l \ Ioi u = Ioc l u := by ext; simp
  rw [← E]
  exact (measureReal_sdiff (μ := (a:Measure ℝ)) (Ioi_subset_Ioi h) measurableSet_Ioi).symm

private lemma joinBand (P B : Measure (FiniteMeasure ℝ)) (μ : FiniteMeasure ℝ)
    (l u h k x : ℝ) (hl : 0 < l) (hu : l ≤ u) (hh : 0 < h)
    (hμ : (μ:Measure ℝ) = (volume.restrict (Ioc l (min u (k*h)))).withDensity
      (fun z : ℝ => ENNReal.ofReal (1/z)))
    (hb : ∀ᵐ (b : FiniteMeasure ℝ) ∂B, (b : Measure ℝ) (Ioc l u) = 0)
    (hp : ∀ g : FiniteMeasure ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ a, g a ∂P) = ∫⁻ b, ∫⁻ c, g (c+b) ∂finitePoissonLaw μ ∂B) :
    (∫ a : FiniteMeasure ℝ,
      (if (a.mass:ℝ)/h < x then ((a:Measure ℝ) (Ioi l)).toReal / h else 0) -
      (if (a.mass:ℝ)/h < x then ((a:Measure ℝ) (Ioi u)).toReal / h else 0) ∂P) =
    ∫ a : FiniteMeasure ℝ, max (min k (max (x - (a.mass:ℝ)/h) 0) - l/h) 0 -
      max (min k (max (x - (a.mass:ℝ)/h) 0) - u/h) 0 ∂P := by
  let f := fun a : FiniteMeasure ℝ => if (a.mass:ℝ) < x*h then (1:ℝ≥0∞) else 0
  have mass : Measurable (fun a : FiniteMeasure ℝ => (a.mass:ℝ)) := by
    have e : (fun a : FiniteMeasure ℝ => (a.mass:ℝ)) =
        fun a : FiniteMeasure ℝ => ((a:Measure ℝ) univ).toReal := by
      funext a
      rw [← FiniteMeasure.ennreal_mass]
      rfl
    rw [e]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toReal
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt mass measurable_const) measurable_const measurable_const
  let A := fun a : FiniteMeasure ℝ => (a:Measure ℝ) (Ioc l u) * f a
  let D := fun a : FiniteMeasure ℝ => ENNReal.ofReal (min (min u (k*h)) (x*h - (a.mass:ℝ)) - l)
  have he : (∫⁻ a, A a ∂P) = ∫⁻ a, D a ∂P := by
    unfold A
    rw [insert_background P B μ _ measurableSet_Ioc hb hp f hf, hμ]
    exact lintegral_congr_ae (ae_of_all _ fun a => band_insertion_length l u (k*h) (x*h) hl a)
  have ha : Measurable A :=
    ((Measure.measurable_coe measurableSet_Ioc).comp measurable_subtype_coe).mul hf
  have hd : Measurable D := by
    exact ((measurable_const.min (measurable_const.sub mass)).sub measurable_const).ennreal_ofReal
  have fa : ∀ᵐ a ∂P, A a < ∞ := ae_of_all _ fun a =>
    ENNReal.mul_lt_top (measure_lt_top _ _) (by unfold f; split <;> simp)
  have fd : ∀ᵐ a ∂P, D a < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have q (a : FiniteMeasure ℝ) :
      (if (a.mass:ℝ)/h < x then ((a:Measure ℝ) (Ioi l)).toReal / h else 0) -
      (if (a.mass:ℝ)/h < x then ((a:Measure ℝ) (Ioi u)).toReal / h else 0) = (A a).toReal / h := by
    simp only [A,f,div_lt_iff₀ hh]
    split_ifs
    · rw [mul_one, ← sub_div,tail_diff a l u hu]
    · simp
  have v (a : FiniteMeasure ℝ) :
      max (min k (max (x - (a.mass:ℝ)/h) 0) - l/h) 0 -
      max (min k (max (x - (a.mass:ℝ)/h) 0) - u/h) 0 = (D a).toReal / h := by
    rw [length_arith _ _ _ _ _ _ hl hu hh]
    unfold D
    rw [ENNReal.toReal_ofReal']
  simp_rw [q,v]
  rw [integral_div,integral_div,integral_toReal ha.aemeasurable fa,
    integral_toReal hd.aemeasurable fd,he]

theorem solution :
    let T := fun a : FiniteMeasure ℝ => (a.mass : ℝ) / (trialMesh : ℝ)
    let ν := fun k : ℕ => trialPhysicalMeasure.restrict
      {a : FiniteMeasure ℝ | (a : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}
    ∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ x : ℝ, 0 < x →
      let L := fun (n : ℕ) (a : FiniteMeasure ℝ) =>
        if T a < x then ((a : Measure ℝ) (Set.Ioi ((1/2:ℝ)^n))).toReal / (trialMesh:ℝ) else 0
      let R := fun (n : ℕ) (a : FiniteMeasure ℝ) =>
        max (min (k:ℝ) (max (x - T a) 0) - (1/2:ℝ)^n / (trialMesh:ℝ)) 0
      ∀ n : ℕ, (∫ a, L (n+1) a - L n a ∂(ν k)) = ∫ a, R (n+1) a - R n a ∂(ν k) := by
  intro T ν k hk x hx L R n
  obtain ⟨B,μ,hμ,hb,hp⟩ := trial_restricted_band_decomposition k hk n
  have hh : 0 < (trialMesh:ℝ) := by norm_num [trialMesh]
  have hu : (1/2:ℝ)^(n+1) ≤ (1/2:ℝ)^n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  exact joinBand (ν k) B μ _ _ _ k x (by positivity) hu hh hμ hb hp
