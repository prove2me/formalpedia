-- Prove2me | solution 1 for FoundationsRL.StatLearning.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:35:27.949955+00:00
-- url     : https://prove2.me/submissions/41dc840f-e6d8-42dd-a36b-dbbbdb701c29

import Mathlib
import Definitions.hex_63.hex_c8.Def_FoundationsRL_StatLearning_excessLoss
import Definitions.hex_20.hex_e5.Def_FoundationsRL_StatLearning_dataLaw
import Definitions.hex_69.hex_82.Def_FoundationsRL_StatLearning_IsERM
open MeasureTheory ProbabilityTheory

namespace FoundationsRL.StatLearning.L4Aux

lemma exp_sum_facts {Z : Type*} [MeasurableSpace Z] (M : Measure Z) [IsProbabilityMeasure M]
    (T : ℕ) (g : Z → ℝ) (hg : Integrable (fun z => Real.exp (g z)) M) :
    Integrable (fun D : Fin T → Z => Real.exp (∑ i, g (D i))) (Measure.pi fun _ => M) ∧
    ∫ D, Real.exp (∑ i, g (D i)) ∂(Measure.pi fun _ : Fin T => M) =
      (∫ z, Real.exp (g z) ∂M) ^ T := by
  have h2 : ∫ D, Real.exp (∑ i, g (D i)) ∂(Measure.pi fun _ : Fin T => M) =
      (∫ z, Real.exp (g z) ∂M) ^ T := by
    simp_rw [Real.exp_sum]
    rw [integral_fintype_prod_eq_pow (fun z => Real.exp (g z)), Fintype.card_fin]
  refine ⟨Integrable.of_integral_ne_zero ?_, h2⟩
  rw [h2]; exact pow_ne_zero _ (integral_exp_pos hg).ne'

lemma hoeff_mgf {Z : Type*} [MeasurableSpace Z] (M : Measure Z) [IsProbabilityMeasure M]
    (X0 : Z → ℝ) (hX : Measurable X0) (a : ℝ) (hb : ∀ᵐ z ∂M, X0 z ∈ Set.Icc a (a + 1))
    (t : ℝ) :
    Integrable (fun z => Real.exp (t * (X0 z - ∫ z', X0 z' ∂M))) M ∧
    ∫ z, Real.exp (t * (X0 z - ∫ z', X0 z' ∂M)) ∂M ≤ Real.exp (t ^ 2 / 8) := by
  have h := hasSubgaussianMGF_of_mem_Icc hX.aemeasurable hb
  refine ⟨h.integrable_exp_mul t, ?_⟩
  calc ∫ z, Real.exp (t * (X0 z - ∫ z', X0 z' ∂M)) ∂M
        = mgf (fun z => X0 z - ∫ z', X0 z' ∂M) M t := rfl
    _ ≤ _ := h.mgf_le t
    _ = _ := by
        congr 1
        rw [show a + 1 - a = (1 : ℝ) by ring]
        norm_num
        ring

lemma tail {Z : Type*} [MeasurableSpace Z] (M : Measure Z) [IsProbabilityMeasure M]
    (T : ℕ) (hT : 0 < T) (X0 : Z → ℝ) (hX : Measurable X0) (a : ℝ)
    (hb : ∀ᵐ z ∂M, X0 z ∈ Set.Icc a (a + 1)) (u : ℝ) (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin T => M).real
        {D | u ≤ (1 / (T : ℝ)) * ∑ i, X0 (D i) - ∫ z, X0 z ∂M} ≤
      Real.exp (-(2 * T * u ^ 2)) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set m := ∫ z, X0 z ∂M with hm
  set t := 4 * (T : ℝ) * u with ht
  have ht0 : 0 ≤ t := by positivity
  let g : Z → ℝ := fun z => (t / T) * (X0 z - m)
  have hg := hoeff_mgf M X0 hX a hb (t / T)
  have hS : ∀ D : Fin T → Z, t * ((1 / (T : ℝ)) * ∑ i, X0 (D i) - m) = ∑ i, g (D i) := by
    intro D
    simp only [g]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpi := exp_sum_facts M T g hg.1
  have hint : Integrable (fun D => Real.exp (t * ((1 / (T : ℝ)) * ∑ i, X0 (D i) - m)))
      (Measure.pi fun _ : Fin T => M) := by
    simp_rw [hS]; exact hpi.1
  have hch := measure_ge_le_exp_mul_mgf
    (X := fun D : Fin T → Z => (1 / (T : ℝ)) * ∑ i, X0 (D i) - m) u ht0 hint
  refine hch.trans ?_
  unfold mgf
  simp_rw [hS]
  rw [hpi.2]
  calc Real.exp (-t * u) * (∫ z, Real.exp (g z) ∂M) ^ T
      ≤ Real.exp (-t * u) * Real.exp ((t / T) ^ 2 / 8) ^ T :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hg.2 T)
          (Real.exp_pos _).le
    _ = Real.exp (-(2 * T * u ^ 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        rw [ht]
        field_simp
        ring

end FoundationsRL.StatLearning.L4Aux

open FoundationsRL.StatLearning FoundationsRL.StatLearning.L4Aux in
theorem solution {X Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Measure (X × Y)) [IsProbabilityMeasure M] (ℓ : Y' → Y → ℝ)
    (F : Finset (X → Y')) (hF : F.Nonempty)
    (hmeas : ∀ f ∈ F, Measurable fun z : X × Y => ℓ (f z.1) z.2)
    (hbdd : ∀ f ∈ F, ∀ᵐ z ∂M, ℓ (f z.1) z.2 ∈ Set.Icc (0 : ℝ) 1)
    (T : ℕ) (hT : 0 < T) (fhat : (Fin T → X × Y) → X → Y') (hfhat : IsERM ℓ F fhat)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (dataLaw M T).real {D | excessLoss M ℓ F hF (fhat D) ≤
      2 * Real.sqrt (Real.log (2 * (F.card : ℝ) / δ) / (2 * (T : ℝ)))} := by
  classical
  have : IsProbabilityMeasure (dataLaw M T) := by unfold dataLaw; infer_instance
  obtain ⟨fs, hfs, hfsmin⟩ := Finset.exists_mem_eq_inf' hF (popLoss M ℓ)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hcard1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
  have hcard : (0 : ℝ) < F.card := by linarith
  set u := Real.sqrt (Real.log (2 * (F.card : ℝ) / δ) / (2 * (T : ℝ))) with hu
  have hlogpos : 0 ≤ Real.log (2 * (F.card : ℝ) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; nlinarith)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : 2 * T * u ^ 2 = Real.log (2 * F.card / δ) := by
    rw [hu, Real.sq_sqrt (by positivity)]; field_simp
  have hexp : Real.exp (-(2 * T * u ^ 2)) = δ / (2 * F.card) := by
    rw [hu2, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  let A : (X → Y') → Set (Fin T → X × Y) := fun f =>
    {D | u ≤ (1 / (T : ℝ)) * ∑ i, ℓ (f (D i).1) (D i).2 - ∫ z, ℓ (f z.1) z.2 ∂M}
  let B : (X → Y') → Set (Fin T → X × Y) := fun f =>
    {D | u ≤ (1 / (T : ℝ)) * ∑ i, (-ℓ (f (D i).1) (D i).2) - ∫ z, -ℓ (f z.1) z.2 ∂M}
  set G := {D | excessLoss M ℓ F hF (fhat D) ≤ 2 * u} with hG
  have hsub : Gᶜ ⊆ ⋃ f ∈ F, (A f ∪ B f) := by
    intro D hD
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists, Set.mem_union, not_or] at hcon
    apply hD
    have h1 := hcon (fhat D) (hfhat.mem D)
    have h2 := hcon fs hfs
    simp only [A, B, Set.mem_ofPred_eq, not_le, Finset.sum_neg_distrib, integral_neg, mul_neg,
      sub_neg_eq_add] at h1 h2
    have hm := hfhat.isMin D fs hfs
    simp only [empLoss] at hm
    show excessLoss M ℓ F hF (fhat D) ≤ 2 * u
    unfold excessLoss
    rw [hfsmin]
    unfold popLoss
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hA : ∀ f ∈ F, (dataLaw M T).real (A f) ≤ δ / (2 * F.card) := fun f hf =>
    (tail M T hT _ (hmeas f hf) 0 (by simpa using hbdd f hf) u hu0).trans hexp.le
  have hB : ∀ f ∈ F, (dataLaw M T).real (B f) ≤ δ / (2 * F.card) := fun f hf =>
    (tail M T hT _ (hmeas f hf).neg (-1) (by
      filter_upwards [hbdd f hf] with z hz
      constructor <;> simp <;> linarith [hz.1, hz.2]) u hu0).trans hexp.le
  have hbad : (dataLaw M T).real Gᶜ ≤ δ := by
    calc (dataLaw M T).real Gᶜ ≤ (dataLaw M T).real (⋃ f ∈ F, (A f ∪ B f)) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ f ∈ F, (dataLaw M T).real (A f ∪ B f) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ f ∈ F, (δ / (2 * F.card) + δ / (2 * F.card)) :=
          Finset.sum_le_sum fun f hf =>
            (measureReal_union_le _ _).trans (add_le_add (hA f hf) (hB f hf))
      _ = δ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp; ring
  have h1 : (1 : ℝ) ≤ (dataLaw M T).real G + (dataLaw M T).real Gᶜ := by
    have := measureReal_union_le (μ := dataLaw M T) G Gᶜ
    rwa [Set.union_compl_self, probReal_univ] at this
  linarith
