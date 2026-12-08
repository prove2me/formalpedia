-- Prove2me | solution 1 for Kyprianou.Ch10.Round21.dc7_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T03:33:40.771236+00:00
-- url     : https://prove2.me/submissions/b7f82925-80a3-469d-96c8-76c798abb59a

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Theorems.hex_e2.hex_90.Thm_Kyprianou_Ch10_LampertiRepair_negative_laplace_determines_real_measure

open MeasureTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem _root_.solution
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hmass : μ Set.univ = ν Set.univ)
    (hμint : ∀ q > (0 : ℝ), Integrable (fun x : ℝ => Real.exp (-q * x) * x) μ)
    (hνint : ∀ q > (0 : ℝ), Integrable (fun x : ℝ => Real.exp (-q * x) * x) ν)
    (heq : ∀ q > (0 : ℝ),
      (∫ x, Real.exp (-q * x) ∂(μ.withDensity fun x : ℝ => ENNReal.ofReal x)) =
        ∫ x, Real.exp (-q * x) ∂(ν.withDensity fun x : ℝ => ENNReal.ofReal x)) :
    μ = ν := by
  classical
  -- The size-bias tilt density and its reciprocal.
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal x with hf_def
  set g : ℝ → ℝ≥0∞ := fun x => (ENNReal.ofReal x)⁻¹ with hg_def
  have hf_meas : Measurable f := ENNReal.measurable_ofReal
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.inv
  have hf_top : ∀ᵐ x ∂μ, f x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hf_top' : ∀ᵐ x ∂ν, f x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  -- On the support `[0, ∞)` the tilt density is the identity, a.e.
  have hae : ∀ q : ℝ, (fun x : ℝ => Real.exp (-q * x) * (f x).toReal) =ᵐ[μ]
      (fun x : ℝ => Real.exp (-q * x) * x) := by
    intro q
    change ∀ᵐ x ∂μ, Real.exp (-q * x) * (f x).toReal = Real.exp (-q * x) * x
    rw [MeasureTheory.ae_iff]
    apply measure_mono_null _ hμ0
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    by_contra hcon
    exact hx (by
      have hx0 : (0 : ℝ) ≤ x :=
        not_lt.mp (fun hlt => hcon (Set.mem_Iio.mpr hlt))
      simp [hf_def, ENNReal.toReal_ofReal hx0])
  have hae' : ∀ q : ℝ, (fun x : ℝ => Real.exp (-q * x) * (f x).toReal) =ᵐ[ν]
      (fun x : ℝ => Real.exp (-q * x) * x) := by
    intro q
    change ∀ᵐ x ∂ν, Real.exp (-q * x) * (f x).toReal = Real.exp (-q * x) * x
    rw [MeasureTheory.ae_iff]
    apply measure_mono_null _ hν0
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    by_contra hcon
    exact hx (by
      have hx0 : (0 : ℝ) ≤ x :=
        not_lt.mp (fun hlt => hcon (Set.mem_Iio.mpr hlt))
      simp [hf_def, ENNReal.toReal_ofReal hx0])
  -- Step (i): the tilted Laplace integral is the `x`-weighted integral.
  have hconv : ∀ q > (0 : ℝ),
      (∫ x, Real.exp (-q * x) ∂(μ.withDensity f)) =
        ∫ x, Real.exp (-q * x) * x ∂μ := by
    intro q _
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
    apply integral_congr_ae
    filter_upwards [hae q] with x hx
    rw [smul_eq_mul, mul_comm ((f x).toReal) (Real.exp (-q * x))]
    exact hx
  have hconv' : ∀ q > (0 : ℝ),
      (∫ x, Real.exp (-q * x) ∂(ν.withDensity f)) =
        ∫ x, Real.exp (-q * x) * x ∂ν := by
    intro q _
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_top']
    apply integral_congr_ae
    filter_upwards [hae' q] with x hx
    rw [smul_eq_mul, mul_comm ((f x).toReal) (Real.exp (-q * x))]
    exact hx
  -- Step (ii): H-08's integrability hypotheses for the tilted measures.
  have htilt_int : ∀ q > (0 : ℝ),
      Integrable (fun x : ℝ => Real.exp (-q * x)) (μ.withDensity f) := by
    intro q hq
    rw [integrable_withDensity_iff hf_meas hf_top]
    exact (hμint q hq).congr (hae q).symm
  have htilt_int' : ∀ q > (0 : ℝ),
      Integrable (fun x : ℝ => Real.exp (-q * x)) (ν.withDensity f) := by
    intro q hq
    rw [integrable_withDensity_iff hf_meas hf_top']
    exact (hνint q hq).congr (hae' q).symm
  -- Step (iii): the tilted measures are equal, by H-08.
  have htilt : μ.withDensity f = ν.withDensity f := by
    refine Kyprianou.Ch10.LampertiRepair.negative_laplace_determines_real_measure
      (μ.withDensity f) (ν.withDensity f) htilt_int htilt_int' ?_
    intro q hq
    exact heq q hq
  -- The tilt density times its reciprocal is `1` on `(0, ∞)`.
  have hfg : ∀ x : ℝ, x ∈ Set.Ioi 0 → (f * g) x = 1 := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hne : ENNReal.ofReal x ≠ 0 :=
      fun h => not_le.mpr hx0 (ENNReal.ofReal_eq_zero.mp h)
    simp only [Pi.mul_apply, hf_def, hg_def]
    exact ENNReal.mul_inv_cancel hne ENNReal.ofReal_lt_top.ne
  -- Step (iv): the tilted measure recovers the population on `(0, ∞)`.
  have hrec : ∀ s : Set ℝ, MeasurableSet s →
      μ (s ∩ Set.Ioi 0) = ν (s ∩ Set.Ioi 0) := by
    intro s hs
    have key : ∀ (ρ : Measure ℝ), ρ (s ∩ Set.Ioi 0) =
        ∫⁻ x in s ∩ Set.Ioi 0, g x ∂(ρ.withDensity f) := by
      intro ρ
      calc ρ (s ∩ Set.Ioi 0)
          = ∫⁻ _ in s ∩ Set.Ioi 0, (1 : ℝ≥0∞) ∂ρ := by
            rw [setLIntegral_const, one_mul]
        _ = ∫⁻ x in s ∩ Set.Ioi 0, (f * g) x ∂ρ := by
            apply setLIntegral_congr_fun (hs.inter measurableSet_Ioi)
            intro x hx
            exact (hfg x hx.2).symm
        _ = ∫⁻ x in s ∩ Set.Ioi 0, g x ∂(ρ.withDensity f) := by
            rw [setLIntegral_withDensity_eq_setLIntegral_mul ρ hf_meas hg_meas
              (hs.inter measurableSet_Ioi)]
    rw [key μ, key ν, htilt]
  -- Step (v): the atom at `0` is forced by the total mass.
  have hIoi : μ (Set.Ioi 0) = ν (Set.Ioi 0) := by
    have h := hrec Set.univ MeasurableSet.univ
    simpa using h
  have huniv : ∀ (ρ : Measure ℝ), ρ (Set.Iio 0) = 0 →
      ρ Set.univ = ρ {0} + ρ (Set.Ioi 0) := by
    intro ρ hρ0
    have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici (0 : ℝ)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact (not_lt_of_ge (Set.mem_Ici.mp hx2)) (Set.mem_Iio.mp hx1)
    have hdisj2 : Disjoint ({0} : Set ℝ) (Set.Ioi 0) :=
      Set.disjoint_singleton_left.2 (by simp)
    have h1 : (Set.univ : Set ℝ) = Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ) := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ici, true_iff]
      exact lt_or_ge x 0
    have h2 : Set.Ici (0 : ℝ) = ({0} : Set ℝ) ∪ Set.Ioi (0 : ℝ) := by
      ext x
      simp only [Set.mem_Ici, Set.mem_singleton_iff, Set.mem_union, Set.mem_Ioi]
      constructor
      · intro h
        rcases le_iff_eq_or_lt.mp h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      · rintro (rfl | h)
        · exact le_refl 0
        · exact le_of_lt h
    calc ρ Set.univ = ρ (Set.Iio 0 ∪ Set.Ici 0) := by rw [h1]
      _ = ρ (Set.Iio 0) + ρ (Set.Ici 0) :=
          measure_union hdisj1 measurableSet_Ici
      _ = ρ {0} + ρ (Set.Ioi 0) := by
          rw [hρ0, zero_add, h2, measure_union hdisj2 measurableSet_Ioi]
  have h0 : μ {0} = ν {0} := by
    have hμu := huniv μ hμ0
    have hνu := huniv ν hν0
    rw [hμu, hνu] at hmass
    rw [hIoi] at hmass
    exact WithTop.add_right_cancel (measure_ne_top ν _) hmass
  -- Step (vi): assemble by extensionality.
  apply Measure.ext
  intro s hs
  have hsplit : ∀ (ρ : Measure ℝ),
      ρ s = ρ (s ∩ Set.Ioi 0) + ρ (s ∩ Set.Iic 0) := by
    intro ρ
    have hdisj : Disjoint (s ∩ Set.Ioi 0) (s ∩ Set.Iic 0) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact (not_lt_of_ge (Set.mem_Iic.mp hx2.2)) (Set.mem_Ioi.mp hx1.2)
    have hun : (s ∩ Set.Ioi 0) ∪ (s ∩ Set.Iic 0) = s := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro h
        rcases lt_or_ge x 0 with h' | h'
        · exact Or.inr ⟨h, le_of_lt h'⟩
        · rcases le_iff_eq_or_lt.mp h' with h'' | h''
          · exact Or.inr ⟨h, le_of_eq h''.symm⟩
          · exact Or.inl ⟨h, h''⟩
    calc ρ s = ρ ((s ∩ Set.Ioi 0) ∪ (s ∩ Set.Iic 0)) := by rw [hun]
      _ = ρ (s ∩ Set.Ioi 0) + ρ (s ∩ Set.Iic 0) :=
          measure_union hdisj (hs.inter measurableSet_Iic)
  have hIic : ∀ (ρ : Measure ℝ), ρ (Set.Iio 0) = 0 →
      ρ (s ∩ Set.Iic 0) = ρ (s ∩ {0}) := by
    intro ρ hρ0
    have hdisj : Disjoint (s ∩ {0}) (s ∩ Set.Iio 0) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hx0 : x = 0 := Set.mem_singleton_iff.mp hx1.2
      subst hx0
      exact absurd (Set.mem_Iio.mp hx2.2) (lt_irrefl 0)
    have hun : (s ∩ {0}) ∪ (s ∩ Set.Iio 0) = s ∩ Set.Iic 0 := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_Iio, Set.mem_Iic]
      constructor
      · rintro (⟨h, rfl⟩ | ⟨h, hlt⟩)
        · exact ⟨h, le_refl 0⟩
        · exact ⟨h, le_of_lt hlt⟩
      · rintro ⟨h, hle⟩
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl ⟨h, heq⟩
        · exact Or.inr ⟨h, hlt⟩
    calc ρ (s ∩ Set.Iic 0) = ρ ((s ∩ {0}) ∪ (s ∩ Set.Iio 0)) := by rw [hun]
      _ = ρ (s ∩ {0}) + ρ (s ∩ Set.Iio 0) :=
          measure_union hdisj (hs.inter measurableSet_Iio)
      _ = ρ (s ∩ {0}) := by
          have hz : ρ (s ∩ Set.Iio 0) = 0 :=
            measure_mono_null Set.inter_subset_right hρ0
          rw [hz, add_zero]
  have hsing : μ (s ∩ {0}) = ν (s ∩ {0}) := by
    by_cases h0mem : (0 : ℝ) ∈ s
    · have e1 : s ∩ {0} = {0} := by
        apply Set.Subset.antisymm
        · intro x hx
          exact hx.2
        · intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨h0mem, Set.mem_singleton_iff.mpr rfl⟩
      rw [e1]
      exact h0
    · have e1 : s ∩ {0} = ∅ := by
        refine Set.Subset.antisymm ?_ (Set.empty_subset _)
        intro x hx
        rw [Set.mem_inter_iff, Set.mem_singleton_iff] at hx
        exact (h0mem (hx.2 ▸ hx.1)).elim
      rw [e1]
      simp
  calc μ s = μ (s ∩ Set.Ioi 0) + μ (s ∩ Set.Iic 0) := hsplit μ
    _ = ν (s ∩ Set.Ioi 0) + μ (s ∩ Set.Iic 0) := by rw [hrec s hs]
    _ = ν (s ∩ Set.Ioi 0) + ν (s ∩ Set.Iic 0) := by
        rw [hIic μ hμ0, hIic ν hν0, hsing]
    _ = ν s := (hsplit ν).symm
