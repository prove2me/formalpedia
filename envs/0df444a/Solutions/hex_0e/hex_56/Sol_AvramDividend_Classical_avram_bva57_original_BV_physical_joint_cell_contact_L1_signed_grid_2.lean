-- Prove2me | solution 2 for AvramDividend.Classical.avram_bva57_original_BV_physical_joint_cell_contact_L1_signed_grid
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T13:03:25.4412+00:00
-- url     : https://prove2.me/submissions/14f4f941-d6c0-44de-aa37-921ff84b388b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_08.hex_e2.Thm_AvramDividend_Classical_avram_bva58_original_BV_cofinal_compensated_negative_mark_signed_budget
import Theorems.hex_87.hex_75.Thm_AvramDividend_Classical_avram_bva59_original_BV_canonical_compensated_jump_grid_physical_cash_contact_error
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
        w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 < T)
    (hInfinite : ¬ X.ν (Iio (0 : ℝ)) < ⊤) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
      (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * T)) * w (riskProcess X x D S ω) else 0)
    ∃ N ErrCell ErrContact : ℕ → Ω → ℝ,
      (∀ m, Integrable (N m) P ∧ (∫ ω, N m ω ∂P) ≤ 0) ∧
      (∀ m, Integrable (fun ω => max (ErrCell m ω) 0) P) ∧
      (∀ m, Integrable (fun ω => max (ErrContact m ω) 0) P) ∧
      (∀ m, ∀ᵐ ω ∂P, F m ω ≤ w x + N m ω +
        max (ErrCell m ω) 0 + max (ErrContact m ω) 0) ∧
      Tendsto (fun m =>
        ∫ ω, max (ErrCell m ω) 0 + max (ErrContact m ω) 0 ∂P)
        atTop (𝓝 (0 : ℝ)) := by
  -- Exact cofinal uniform physical mesh; no replacement process or finite-activity reduction.
  let u : ℕ → ℕ → ℝ≥0 :=
    fun n i => ⟨T * (i : ℝ) / ((n : ℝ) + 2), by positivity⟩
  have hu0 : ∀ n, u n 0 = 0 := by
    intro n
    apply Subtype.ext
    simp [u]
  have huniform : ∀ n i,
      (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2) := by
    intro n i
    rfl
  obtain ⟨a, b, ha, ha2, hab, hinside, hcover, hN⟩ :=
    avram_bva58_original_BV_cofinal_compensated_negative_mark_signed_budget
      X hBV q hq w C hC hw_cont hw_neg hw_smooth hw_gen
      x D hD T hT u hu0 huniform
  obtain ⟨ErrCell, ErrContact, hCell, hContact, hCash, hSmall⟩ :=
    avram_bva59_original_BV_canonical_compensated_jump_grid_physical_cash_contact_error
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      T hT hInfinite u hu0 huniform a b ha ha2 hab hinside hcover
  let N : ℕ → Ω → ℝ := fun n ω =>
    let M : ℝ≥0 → Ω → ℝ := fun S ω =>
      let τ : Ω → ℝ≥0 := fun ω' =>
        (min (ruinTime X x D ω') (S : ℝ≥0∞)).toNNReal
      let E : Set (ℝ≥0 × Ω) := {p |
        (p.1 : ℝ≥0∞) ≤ (τ p.2 : ℝ≥0∞) ∧
          Function.leftLim
            (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
              ∈ Icc (a n) (b n)}
      let G : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
        if p.1 ∈ E ∧ p.2 < 0 then
          Real.exp (-(q * (p.1.1 : ℝ))) *
            (w (Function.leftLim
                (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2)
                p.1.1 + p.2) -
             w (Function.leftLim
                (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2)
                p.1.1))
        else 0
      let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
        if (p.1.1 : ℝ≥0∞) ≤ (τ p.1.2 : ℝ≥0∞) then G p else 0
      let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω' =>
        ((Measure.count.restrict
          {v : ℝ≥0 | 0 < v ∧
            X.X v ω' - Function.leftLim (fun r : ℝ≥0 => X.X r ω') v ≠ 0}).map
          (fun v : ℝ≥0 => (v,
            X.X v ω' - Function.leftLim (fun r : ℝ≥0 => X.X r ω') v)))
      (∫ p, H ((p.1, ω), p.2) ∂(NX ω)) -
        (∫ t, ∫ z, H ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
          ∂(((volume : Measure ℝ).restrict (Icc 0 (S : ℝ))).map Real.toNNReal))
    (Finset.sum (Finset.range (n + 1))
      (fun i => M (u n (i + 1)) ω - M (u n i) ω)) + (0 : ℝ)
  dsimp only
  refine ⟨N, ErrCell, ErrContact, ?_, hCell, hContact, ?_, hSmall⟩
  · intro m
    simpa only [N] using hN m
  · intro m
    simpa only [N] using hCash m
