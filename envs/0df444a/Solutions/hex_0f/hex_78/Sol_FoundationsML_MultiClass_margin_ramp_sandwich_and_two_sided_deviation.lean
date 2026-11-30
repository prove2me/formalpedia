-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_ramp_sandwich_and_two_sided_deviation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:32:12.454027+00:00
-- url     : https://prove2.me/submissions/7f6f9e42-ebcb-444e-bf0a-089b5715c694

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory

theorem solution {S : Type} [MeasurableSpace S] (P Pn : Measure S) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Pn] (f : S → ℝ) (hf : Measurable f) (δ E : ℝ) (hδ : 0 < δ) :
    let φ₁ : ℝ → ℝ := fun u => max 0 (min 1 (1 - u))
    let φ₂ : ℝ → ℝ := fun u => max 0 (min 1 (-u))
    (Pn.real {x | f x ≤ 0} ≤ ∫ x, φ₁ (f x / δ) ∂Pn ∧
      ∫ x, φ₁ (f x / δ) ∂Pn ≤ Pn.real {x | f x ≤ 0} + Pn.real {x | 0 < f x ∧ f x ≤ δ}) ∧
    (∫ x, φ₂ (f x / δ) ∂Pn ≤ Pn.real {x | f x ≤ 0} ∧
      Pn.real {x | f x ≤ 0} - Pn.real {x | -δ < f x ∧ f x ≤ 0} ≤ ∫ x, φ₂ (f x / δ) ∂Pn) ∧
    (P.real {x | f x ≤ 0} ≤ ∫ x, φ₁ (f x / δ) ∂Pn + E →
      ∫ x, φ₂ (f x / δ) ∂Pn - E ≤ P.real {x | f x ≤ 0} →
      |Pn.real {x | f x ≤ 0} - P.real {x | f x ≤ 0}| ≤ Pn.real {x | |f x| ≤ δ} + E) := by
  intro φ₁ φ₂
  have hφ₁m : Measurable φ₁ := by fun_prop
  have hφ₂m : Measurable φ₂ := by fun_prop
  have hb : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ u, 0 ≤ φ u ∧ φ u ≤ 1) →
      Integrable (fun x => φ (f x / δ)) Pn := by
    intro φ hm h01
    refine (integrable_const (1 : ℝ)).mono' (hm.comp (hf.div_const δ)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]; exact (h01 _).2
  have h01₁ : ∀ u, 0 ≤ φ₁ u ∧ φ₁ u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h01₂ : ∀ u, 0 ≤ φ₂ u ∧ φ₂ u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hI₁ := hb φ₁ hφ₁m h01₁
  have hI₂ := hb φ₂ hφ₂m h01₂
  -- measurable sets
  have m0 : MeasurableSet {x | f x ≤ 0} := measurableSet_le hf measurable_const
  have mδ : MeasurableSet {x | f x ≤ δ} := measurableSet_le hf measurable_const
  have mm : MeasurableSet {x | f x ≤ -δ} := measurableSet_le hf measurable_const
  have ind : ∀ s : Set S, MeasurableSet s → ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂Pn = Pn.real s :=
    fun s hs => by
      rw [integral_indicator hs]; simp [Measure.real]
  have indI : ∀ s : Set S, MeasurableSet s → Integrable (s.indicator (fun _ => (1 : ℝ))) Pn :=
    fun s hs => (integrable_const (1 : ℝ)).indicator hs
  -- set identities
  have e1 : Pn.real {x | f x ≤ δ} = Pn.real {x | f x ≤ 0} + Pn.real {x | 0 < f x ∧ f x ≤ δ} := by
    have hs : {x | f x ≤ δ} = {x | f x ≤ 0} ∪ ({x | 0 < f x} ∩ {x | f x ≤ δ}) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      constructor
      · intro h; by_cases h0 : f x ≤ 0
        · exact Or.inl h0
        · exact Or.inr ⟨lt_of_not_ge h0, h⟩
      · rintro (h | ⟨_, h⟩) <;> linarith
    have hd : Disjoint {x | f x ≤ 0} ({x | 0 < f x} ∩ {x | f x ≤ δ}) := by
      rw [Set.disjoint_left]; rintro x h0 ⟨h1, _⟩; simp only [Set.mem_ofPred_eq] at h0 h1; linarith
    rw [hs, measureReal_union hd ((measurableSet_lt measurable_const hf).inter mδ)]; rfl
  have e2 : Pn.real {x | f x ≤ 0} = Pn.real {x | f x ≤ -δ} + Pn.real {x | -δ < f x ∧ f x ≤ 0} := by
    have hs : {x | f x ≤ 0} = {x | f x ≤ -δ} ∪ ({x | -δ < f x} ∩ {x | f x ≤ 0}) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      constructor
      · intro h; by_cases h0 : f x ≤ -δ
        · exact Or.inl h0
        · exact Or.inr ⟨lt_of_not_ge h0, h⟩
      · rintro (h | ⟨_, h⟩) <;> linarith
    have hd : Disjoint {x | f x ≤ -δ} ({x | -δ < f x} ∩ {x | f x ≤ 0}) := by
      rw [Set.disjoint_left]; rintro x h0 ⟨h1, _⟩; simp only [Set.mem_ofPred_eq] at h0 h1; linarith
    rw [hs, measureReal_union hd ((measurableSet_lt measurable_const hf).inter m0)]; rfl
  have A1 : Pn.real {x | f x ≤ 0} ≤ ∫ x, φ₁ (f x / δ) ∂Pn := by
    rw [← ind _ m0]
    refine integral_mono (indI _ m0) hI₁ fun x => ?_
    by_cases h : f x ≤ 0
    · rw [Set.indicator_of_mem (by exact h)]
      have : f x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hδ.le
      show 1 ≤ max 0 (min 1 (1 - f x / δ))
      rw [min_eq_left (by linarith)]; exact le_max_right _ _
    · rw [Set.indicator_of_notMem (by exact h)]; exact (h01₁ _).1
  have A2 : ∫ x, φ₁ (f x / δ) ∂Pn ≤ Pn.real {x | f x ≤ δ} := by
    rw [← ind _ mδ]
    refine integral_mono hI₁ (indI _ mδ) fun x => ?_
    by_cases h : f x ≤ δ
    · rw [Set.indicator_of_mem (by exact h)]; exact (h01₁ _).2
    · rw [Set.indicator_of_notMem (by exact h)]
      have : 1 ≤ f x / δ := by rw [le_div_iff₀ hδ]; linarith
      show max 0 (min 1 (1 - f x / δ)) ≤ 0
      exact max_le le_rfl (min_le_of_right_le (by linarith))
  have B1 : ∫ x, φ₂ (f x / δ) ∂Pn ≤ Pn.real {x | f x ≤ 0} := by
    rw [← ind _ m0]
    refine integral_mono hI₂ (indI _ m0) fun x => ?_
    by_cases h : f x ≤ 0
    · rw [Set.indicator_of_mem (by exact h)]; exact (h01₂ _).2
    · rw [Set.indicator_of_notMem (by exact h)]
      have : 0 < f x / δ := div_pos (lt_of_not_ge h) hδ
      show max 0 (min 1 (-(f x / δ))) ≤ 0
      exact max_le le_rfl (min_le_of_right_le (by linarith))
  have B2 : Pn.real {x | f x ≤ -δ} ≤ ∫ x, φ₂ (f x / δ) ∂Pn := by
    rw [← ind _ mm]
    refine integral_mono (indI _ mm) hI₂ fun x => ?_
    by_cases h : f x ≤ -δ
    · rw [Set.indicator_of_mem (by exact h)]
      have : f x / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
      show 1 ≤ max 0 (min 1 (-(f x / δ)))
      rw [min_eq_left (by linarith)]; exact le_max_right _ _
    · rw [Set.indicator_of_notMem (by exact h)]; exact (h01₂ _).1
  have mono1 : Pn.real {x | 0 < f x ∧ f x ≤ δ} ≤ Pn.real {x | |f x| ≤ δ} :=
    measureReal_mono (fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢; rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
  have mono2 : Pn.real {x | -δ < f x ∧ f x ≤ 0} ≤ Pn.real {x | |f x| ≤ δ} :=
    measureReal_mono (fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢; rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
  refine ⟨⟨A1, e1 ▸ A2⟩, ⟨B1, by linarith⟩, fun hup hlo => ?_⟩
  rw [abs_le]; constructor <;> linarith
