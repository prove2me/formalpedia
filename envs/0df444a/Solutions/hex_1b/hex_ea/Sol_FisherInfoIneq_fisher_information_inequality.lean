-- Prove2me | solution 1 for FisherInfoIneq.fisher_information_inequality
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T19:49:05.084817+00:00
-- url     : https://prove2.me/submissions/4c8e2eea-9aea-4668-b230-d599f9c8e923

import Mathlib
import Definitions.hex_ef.hex_19.Def_FisherInfoIneq_fisherInfo
import Theorems.hex_d8.hex_94.Thm_FisherInfoIneq_fii_smoothed
import Theorems.hex_14.hex_aa.Thm_FisherInfoIneq_fisherInfo_gaussian_smoothing_tendsto

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open FisherInfoIneq

namespace FisherInfoIneqGoal

lemma hasPDF_of_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}
    (hX₂ : Measurable X₂) (hmap : P₂.map X₂ = P₁.map X₁) (hpdf : HasPDF X₁ P₁) :
    HasPDF X₂ P₂ := by
  rw [hasPDF_iff] at hpdf ⊢
  rw [hmap]
  exact ⟨hX₂.aemeasurable, hpdf.2⟩

lemma hasPDF_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N₁ N₂ : Ω → ℝ} (hN₁ : Measurable N₁) (hN₂ : Measurable N₂)
    (hind : IndepFun N₁ N₂ P) (hpdf₁ : HasPDF N₁ P) :
    HasPDF (N₁ + N₂) P := by
  set μ₁ := P.map N₁
  set μ₂ := P.map N₂
  have : IsProbabilityMeasure μ₁ := Measure.isProbabilityMeasure_map hN₁.aemeasurable
  have : IsProbabilityMeasure μ₂ := Measure.isProbabilityMeasure_map hN₂.aemeasurable
  have : IsProbabilityMeasure (P.map (N₁ + N₂)) :=
    Measure.isProbabilityMeasure_map (hN₁.add hN₂).aemeasurable
  set p₁ : ℝ → ℝ≥0∞ := pdf N₁ P volume
  have hp₁_meas : Measurable p₁ := measurable_pdf N₁ P volume
  have hp₁_eq : μ₁ = volume.withDensity p₁ := map_eq_withDensity_pdf N₁ P volume
  have hprod : P.map (fun ω => (N₁ ω, N₂ ω)) = μ₁.prod μ₂ :=
    (indepFun_iff_map_prod_eq_prod_map_map hN₁.aemeasurable hN₂.aemeasurable).mp hind
  set p₁₂ : ℝ → ℝ≥0∞ := fun z => ∫⁻ y, p₁ (z - y) ∂μ₂
  have hwd : P.map (N₁ + N₂) = volume.withDensity p₁₂ := by
    ext A hA
    rw [Measure.map_apply (hN₁.add hN₂) hA, withDensity_apply _ hA]
    have hA' : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 ∈ A} :=
      (measurable_fst.add measurable_snd) hA
    have hpre : (N₁ + N₂) ⁻¹' A = (fun ω => (N₁ ω, N₂ ω)) ⁻¹' {q : ℝ × ℝ | q.1 + q.2 ∈ A} := rfl
    rw [hpre, ← Measure.map_apply (hN₁.prodMk hN₂) hA', hprod, ← lintegral_indicator_one hA',
      lintegral_prod_symm _ (measurable_one.indicator hA').aemeasurable]
    have hinner : ∀ y : ℝ,
        ∫⁻ x, ({q : ℝ × ℝ | q.1 + q.2 ∈ A}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) ∂μ₁ =
        ∫⁻ z in A, p₁ (z - y) ∂volume := by
      intro y
      have hm_ind : Measurable (fun x : ℝ =>
          {q : ℝ × ℝ | q.1 + q.2 ∈ A}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) :=
        (measurable_one.indicator hA').comp (measurable_id.prodMk measurable_const)
      rw [hp₁_eq, lintegral_withDensity_eq_lintegral_mul _ hp₁_meas hm_ind]
      calc ∫⁻ x, p₁ x * {q : ℝ × ℝ | q.1 + q.2 ∈ A}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) ∂volume
        _ = ∫⁻ z, p₁ (z - y) *
              {q : ℝ × ℝ | q.1 + q.2 ∈ A}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (z - y, y) ∂volume :=
            (lintegral_sub_right_eq_self _ y).symm
        _ = ∫⁻ z, A.indicator (fun z => p₁ (z - y)) z ∂volume := by
            congr 1; ext z
            by_cases hz : z ∈ A <;> simp [hz, sub_add_cancel]
        _ = ∫⁻ z in A, p₁ (z - y) ∂volume := lintegral_indicator hA _
    simp_rw [hinner]
    have hmp : Measurable (Function.uncurry fun y z : ℝ => p₁ (z - y)) :=
      hp₁_meas.comp (measurable_snd.sub measurable_fst)
    exact lintegral_lintegral_swap hmp.aemeasurable
  rw [hasPDF_iff]
  exact ⟨(hN₁.add hN₂).aemeasurable, inferInstance, hwd ▸ withDensity_absolutelyContinuous volume p₁₂⟩

lemma tendsto_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => c * t) (𝓝 (0 : ℝ)) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_pos hc ht

lemma map_const_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → ℝ) (hW : Measurable W) (v : ℝ≥0) (hWlaw : P.map W = gaussianReal 0 v) (c : ℝ) :
    P.map (fun ω => c * W ω) = gaussianReal 0 (⟨c ^ 2, sq_nonneg c⟩ * v) := by
  have hmap : P.map (fun ω => c * W ω) = (P.map W).map (fun x => c * x) :=
    (Measure.map_map (measurable_const_mul c) hW).symm
  rw [hmap, hWlaw, gaussianReal_map_const_mul]
  simp only [mul_zero]
  rfl

lemma iIndepFun_lift_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N₁ N₂ : Ω → ℝ) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂)
    (hind : IndepFun N₁ N₂ P) (γ : Measure ℝ) [IsProbabilityMeasure γ] :
    iIndepFun ![fun q : Ω × ℝ × ℝ => N₁ q.1, fun q => N₂ q.1, fun q => q.2.1, fun q => q.2.2]
      (P.prod (γ.prod γ)) := by
  set P' : Measure (Ω × ℝ × ℝ) := P.prod (γ.prod γ)
  set F : Fin 4 → Ω × ℝ × ℝ → ℝ :=
    ![fun q => N₁ q.1, fun q => N₂ q.1, fun q => q.2.1, fun q => q.2.2]
  have hF_meas : ∀ i : Fin 4, Measurable (F i) := by
    intro i; fin_cases i
    · exact hN₁.comp measurable_fst
    · exact hN₂.comp measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  set A₀ : Set Ω := if (0 : Fin 4) ∈ S then N₁ ⁻¹' sets 0 else univ
  set A₁ : Set Ω := if (1 : Fin 4) ∈ S then N₂ ⁻¹' sets 1 else univ
  set B₂ : Set ℝ := if (2 : Fin 4) ∈ S then sets 2 else univ
  set B₃ : Set ℝ := if (3 : Fin 4) ∈ S then sets 3 else univ
  have hinter : (⋂ i ∈ S, F i ⁻¹' sets i) = (A₀ ∩ A₁) ×ˢ (B₂ ×ˢ B₃) := by
    ext ⟨ω, w₁, w₂⟩
    simp only [mem_iInter, mem_preimage, mem_prod, mem_inter_iff]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · dsimp only [A₀]; split_ifs with h0
        · exact h 0 h0
        · trivial
      · dsimp only [A₁]; split_ifs with h1
        · exact h 1 h1
        · trivial
      · dsimp only [B₂]; split_ifs with h2
        · exact h 2 h2
        · trivial
      · dsimp only [B₃]; split_ifs with h3
        · exact h 3 h3
        · trivial
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩ i hi
      fin_cases i
      · change (0 : Fin 4) ∈ S at hi
        simp only [A₀, hi, ↓reduceIte, mem_preimage] at h0
        simpa [F] using h0
      · change (1 : Fin 4) ∈ S at hi
        simp only [A₁, hi, ↓reduceIte, mem_preimage] at h1
        simpa [F] using h1
      · change (2 : Fin 4) ∈ S at hi
        simp only [B₂, hi, ↓reduceIte] at h2
        simpa [F] using h2
      · change (3 : Fin 4) ∈ S at hi
        simp only [B₃, hi, ↓reduceIte] at h3
        simpa [F] using h3
  have hPA01 : P (A₀ ∩ A₁) = P A₀ * P A₁ := by
    dsimp only [A₀, A₁]
    split_ifs with h0 h1 h1
    · exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) (sets 0) (sets 1)
        (hsets 0 h0) (hsets 1 h1)
    · simp [measure_univ]
    · simp [measure_univ]
    · simp [measure_univ]
  have hLHS : P' (⋂ i ∈ S, F i ⁻¹' sets i) = P A₀ * P A₁ * γ B₂ * γ B₃ := by
    rw [hinter]
    change (P.prod (γ.prod γ)) ((A₀ ∩ A₁) ×ˢ (B₂ ×ˢ B₃)) = _
    rw [Measure.prod_prod, Measure.prod_prod, hPA01]
    ring
  have hterm : ∀ i : Fin 4,
      (if i ∈ S then P' (F i ⁻¹' sets i) else 1) =
      match i with
      | ⟨0, _⟩ => P A₀
      | ⟨1, _⟩ => P A₁
      | ⟨2, _⟩ => γ B₂
      | ⟨3, _⟩ => γ B₃ := by
    intro i
    fin_cases i
    · change (if (0 : Fin 4) ∈ S then P' ((fun q : Ω × ℝ × ℝ => N₁ q.1) ⁻¹' sets 0) else 1) = P A₀
      dsimp only [A₀]
      split_ifs with h0
      · have hpre : (fun q : Ω × ℝ × ℝ => N₁ q.1) ⁻¹' sets 0 = (N₁ ⁻¹' sets 0) ×ˢ univ := by
          ext ⟨ω, w₁, w₂⟩; simp
        rw [hpre]; change (P.prod (γ.prod γ)) ((N₁ ⁻¹' sets 0) ×ˢ univ) = _
        rw [Measure.prod_prod, measure_univ, mul_one]
      · exact measure_univ.symm
    · change (if (1 : Fin 4) ∈ S then P' ((fun q : Ω × ℝ × ℝ => N₂ q.1) ⁻¹' sets 1) else 1) = P A₁
      dsimp only [A₁]
      split_ifs with h1
      · have hpre : (fun q : Ω × ℝ × ℝ => N₂ q.1) ⁻¹' sets 1 = (N₂ ⁻¹' sets 1) ×ˢ univ := by
          ext ⟨ω, w₁, w₂⟩; simp
        rw [hpre]; change (P.prod (γ.prod γ)) ((N₂ ⁻¹' sets 1) ×ˢ univ) = _
        rw [Measure.prod_prod, measure_univ, mul_one]
      · exact measure_univ.symm
    · change (if (2 : Fin 4) ∈ S then P' ((fun q : Ω × ℝ × ℝ => q.2.1) ⁻¹' sets 2) else 1) = γ B₂
      dsimp only [B₂]
      split_ifs with h2
      · have hpre : (fun q : Ω × ℝ × ℝ => q.2.1) ⁻¹' sets 2 = univ ×ˢ (sets 2 ×ˢ univ) := by
          ext ⟨ω, w₁, w₂⟩; simp
        rw [hpre]; change (P.prod (γ.prod γ)) (univ ×ˢ (sets 2 ×ˢ univ)) = _
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
      · exact measure_univ.symm
    · change (if (3 : Fin 4) ∈ S then P' ((fun q : Ω × ℝ × ℝ => q.2.2) ⁻¹' sets 3) else 1) = γ B₃
      dsimp only [B₃]
      split_ifs with h3
      · have hpre : (fun q : Ω × ℝ × ℝ => q.2.2) ⁻¹' sets 3 = univ ×ˢ (univ ×ˢ sets 3) := by
          ext ⟨ω, w₁, w₂⟩; simp
        rw [hpre]; change (P.prod (γ.prod γ)) (univ ×ˢ (univ ×ˢ sets 3)) = _
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
      · exact measure_univ.symm
  have hRHS : ∏ i ∈ S, P' (F i ⁻¹' sets i) = P A₀ * P A₁ * γ B₂ * γ B₃ := by
    calc ∏ i ∈ S, P' (F i ⁻¹' sets i)
      _ = ∏ i : Fin 4, (if i ∈ S then P' (F i ⁻¹' sets i) else 1) := by
          rw [Finset.prod_ite_mem, Finset.univ_inter]
      _ = P A₀ * P A₁ * γ B₂ * γ B₃ := by
          rw [Fin.prod_univ_four]
          simp_rw [hterm]
  rw [hLHS, hRHS]

end FisherInfoIneqGoal

open FisherInfoIneqGoal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N₁ N₂ : Ω → ℝ) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂) (hind : IndepFun N₁ N₂ P)
    (hpdf₁ : HasPDF N₁ P) (hpdf₂ : HasPDF N₂ P) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal ((a + b) ^ 2) * fisherInfo (P.map (N₁ + N₂)) ≤
      ENNReal.ofReal (a ^ 2) * fisherInfo (P.map N₁) +
      ENNReal.ofReal (b ^ 2) * fisherInfo (P.map N₂) := by
  -- Handle trivial case a = 0 ∧ b = 0 first
  by_cases hab0 : a + b = 0
  · simp [hab0]
  have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab0)
  -- Lift to product probability space with two independent standard Gaussians
  set γ : Measure ℝ := gaussianReal 0 1
  set P' : Measure (Ω × ℝ × ℝ) := P.prod (γ.prod γ)
  set N₁' : Ω × ℝ × ℝ → ℝ := fun q => N₁ q.1
  set N₂' : Ω × ℝ × ℝ → ℝ := fun q => N₂ q.1
  set W₁' : Ω × ℝ × ℝ → ℝ := fun q => q.2.1
  set W₂' : Ω × ℝ × ℝ → ℝ := fun q => q.2.2
  have hN₁' : Measurable N₁' := hN₁.comp measurable_fst
  have hN₂' : Measurable N₂' := hN₂.comp measurable_fst
  have hW₁' : Measurable W₁' := measurable_fst.comp measurable_snd
  have hW₂' : Measurable W₂' := measurable_snd.comp measurable_snd
  have hind' : iIndepFun ![N₁', N₂', W₁', W₂'] P' :=
    iIndepFun_lift_prod P N₁ N₂ hN₁ hN₂ hind γ
  have hmeas_fam : ∀ i : Fin 4, Measurable (![N₁', N₂', W₁', W₂'] i) := by
    intro i; fin_cases i <;> assumption
  -- Marginal laws on P'
  have hmap_fst : P'.map Prod.fst = P := by
    simp [P', Measure.map_fst_prod]
  have hmap_snd : P'.map Prod.snd = γ.prod γ := by
    simp [P', Measure.map_snd_prod]
  have hmap_N₁ : P'.map N₁' = P.map N₁ := by
    change P'.map (N₁ ∘ Prod.fst) = P.map N₁
    rw [← Measure.map_map hN₁ measurable_fst, hmap_fst]
  have hmap_N₂ : P'.map N₂' = P.map N₂ := by
    change P'.map (N₂ ∘ Prod.fst) = P.map N₂
    rw [← Measure.map_map hN₂ measurable_fst, hmap_fst]
  have hmap_N12 : P'.map (N₁' + N₂') = P.map (N₁ + N₂) := by
    have heq : N₁' + N₂' = (N₁ + N₂) ∘ Prod.fst := rfl
    rw [heq, ← Measure.map_map (hN₁.add hN₂) measurable_fst, hmap_fst]
  have hW₁'law : P'.map W₁' = gaussianReal 0 1 := by
    change P'.map (Prod.fst ∘ Prod.snd) = γ
    rw [← Measure.map_map measurable_fst measurable_snd, hmap_snd]
    simp [Measure.map_fst_prod]
  have hW₂'law : P'.map W₂' = gaussianReal 0 1 := by
    change P'.map (Prod.snd ∘ Prod.snd) = γ
    rw [← Measure.map_map measurable_snd measurable_snd, hmap_snd]
    simp [Measure.map_snd_prod]
  -- HasPDF for N₁', N₂', and N₁' + N₂'
  have hpdf₁' : HasPDF N₁' P' := hasPDF_of_map_eq hN₁' hmap_N₁ hpdf₁
  have hpdf₂' : HasPDF N₂' P' := hasPDF_of_map_eq hN₂' hmap_N₂ hpdf₂
  have hpdf₁₂ : HasPDF (N₁ + N₂) P := hasPDF_add_of_indepFun P hN₁ hN₂ hind hpdf₁
  have hpdf₁₂' : HasPDF (N₁' + N₂') P' := hasPDF_of_map_eq (hN₁'.add hN₂') hmap_N12 hpdf₁₂
  -- Combined standard Gaussian W' = (√a W₁' + √b W₂') / √(a + b)
  set W' : Ω × ℝ × ℝ → ℝ := fun q => (Real.sqrt a * W₁' q + Real.sqrt b * W₂' q) / Real.sqrt (a + b)
  have hW' : Measurable W' :=
    ((measurable_const.mul hW₁').add (measurable_const.mul hW₂')).div_const _
  have hind_N1_W1 : IndepFun N₁' W₁' P' := by
    simpa using hind'.indepFun (show (0 : Fin 4) ≠ 2 by decide)
  have hind_N2_W2 : IndepFun N₂' W₂' P' := by
    simpa using hind'.indepFun (show (1 : Fin 4) ≠ 3 by decide)
  have hind_W1_W2 : IndepFun W₁' W₂' P' := by
    simpa using hind'.indepFun (show (2 : Fin 4) ≠ 3 by decide)
  have hind_N12_W' : IndepFun (N₁' + N₂') W' P' := by
    set S : Finset (Fin 4) := {0, 1}
    set T : Finset (Fin 4) := {2, 3}
    have hdisj : Disjoint S T := by decide
    have hST := hind'.indepFun_finset S T hdisj hmeas_fam
    let φ₁ : (S → ℝ) → ℝ := fun f => f ⟨0, by decide⟩ + f ⟨1, by decide⟩
    let φ₂ : (T → ℝ) → ℝ := fun f =>
      (Real.sqrt a * f ⟨2, by decide⟩ + Real.sqrt b * f ⟨3, by decide⟩) / Real.sqrt (a + b)
    have hcomp := hST.comp (by fun_prop : Measurable φ₁) (by fun_prop : Measurable φ₂)
    convert hcomp using 1
    · ext q; simp [φ₁]
    · ext q; simp [φ₂, W']
  have hW'law : P'.map W' = gaussianReal 0 1 := by
    have hZ1 : P'.map (fun q => Real.sqrt a * W₁' q) = gaussianReal 0 ⟨a, ha⟩ := by
      rw [map_const_mul_gaussianReal P' W₁' hW₁' 1 hW₁'law (Real.sqrt a)]
      congr 1; apply NNReal.eq; change (Real.sqrt a) ^ 2 * 1 = a; rw [mul_one, Real.sq_sqrt ha]
    have hZ2 : P'.map (fun q => Real.sqrt b * W₂' q) = gaussianReal 0 ⟨b, hb⟩ := by
      rw [map_const_mul_gaussianReal P' W₂' hW₂' 1 hW₂'law (Real.sqrt b)]
      congr 1; apply NNReal.eq; change (Real.sqrt b) ^ 2 * 1 = b; rw [mul_one, Real.sq_sqrt hb]
    have hind_Z : IndepFun (fun q => Real.sqrt a * W₁' q) (fun q => Real.sqrt b * W₂' q) P' :=
      hind_W1_W2.comp (measurable_const_mul _) (measurable_const_mul _)
    set Zsum : Ω × ℝ × ℝ → ℝ := fun q => Real.sqrt a * W₁' q + Real.sqrt b * W₂' q
    have hZsum_meas : Measurable Zsum :=
      (measurable_const.mul hW₁').add (measurable_const.mul hW₂')
    have hZsum : P'.map Zsum = gaussianReal 0 ⟨a + b, hab_pos.le⟩ := by
      have h := gaussianReal_add_gaussianReal_of_indepFun hind_Z hZ1 hZ2
      have hfun : Zsum = (fun q => Real.sqrt a * W₁' q) + (fun q => Real.sqrt b * W₂' q) := rfl
      rw [hfun, h, add_zero]
      congr 1
    have hW'_eq : W' = fun q => (Real.sqrt (a + b))⁻¹ * Zsum q := by
      ext q; simp [W', Zsum, div_eq_inv_mul]
    rw [hW'_eq, map_const_mul_gaussianReal P' Zsum hZsum_meas
      ⟨a + b, hab_pos.le⟩ hZsum (Real.sqrt (a + b))⁻¹]
    congr 1; ext
    change ((Real.sqrt (a + b))⁻¹) ^ 2 * (a + b) = 1
    rw [inv_pow, Real.sq_sqrt hab_pos.le, inv_mul_cancel₀ hab_pos.ne']
  -- Smoothed inequality for every t > 0 via M5
  let X₁ : ℝ → Ω × ℝ × ℝ → ℝ := fun t q => N₁' q + Real.sqrt (a * t) * W₁' q
  let X₂ : ℝ → Ω × ℝ × ℝ → ℝ := fun t q => N₂' q + Real.sqrt (b * t) * W₂' q
  have hsmoothed : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ENNReal.ofReal ((a + b) ^ 2) * fisherInfo (P'.map (X₁ t + X₂ t)) ≤
      ENNReal.ofReal (a ^ 2) * fisherInfo (P'.map (X₁ t)) +
      ENNReal.ofReal (b ^ 2) * fisherInfo (P'.map (X₂ t)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact FisherInfoIneq.fii_smoothed P' N₁' N₂' W₁' W₂' (X₁ t) (X₂ t)
      hN₁' hN₂' hW₁' hW₂' hind' hW₁'law hW₂'law a b t ha hb ht
      (fun _ => rfl) (fun _ => rfl)
  -- Limits as t ↓ 0 via M6
  have hlim_LHS : Tendsto (fun t : ℝ =>
        ENNReal.ofReal ((a + b) ^ 2) * fisherInfo (P'.map (X₁ t + X₂ t)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((a + b) ^ 2) * fisherInfo (P.map (N₁ + N₂)))) := by
    have hM6 := FisherInfoIneq.fisherInfo_gaussian_smoothing_tendsto P' (N₁' + N₂') W'
      (hN₁'.add hN₂') hW' hind_N12_W' hW'law hpdf₁₂'
    have hcomp := hM6.comp (tendsto_mul_nhdsGT_zero hab_pos)
    have heq_ev : (fun t : ℝ => fisherInfo (P'.map (X₁ t + X₂ t))) =ᶠ[𝓝[>] 0]
        (fun t : ℝ => fisherInfo (P'.map (fun q => (N₁' + N₂') q + Real.sqrt ((a + b) * t) * W' q))) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      congr 2; ext q
      simp only [Pi.add_apply, X₁, X₂, W']
      have hsq_ab : Real.sqrt ((a + b) * t) = Real.sqrt (a + b) * Real.sqrt t :=
        Real.sqrt_mul hab_pos.le t
      have hsq_a : Real.sqrt (a * t) = Real.sqrt a * Real.sqrt t := Real.sqrt_mul ha t
      have hsq_b : Real.sqrt (b * t) = Real.sqrt b * Real.sqrt t := Real.sqrt_mul hb t
      have hne : Real.sqrt (a + b) ≠ 0 := (Real.sqrt_pos.mpr hab_pos).ne'
      rw [hsq_ab, hsq_a, hsq_b]
      field_simp
      ring
    have hlim_J : Tendsto (fun t : ℝ => fisherInfo (P'.map (X₁ t + X₂ t)))
        (𝓝[>] 0) (𝓝 (fisherInfo (P.map (N₁ + N₂)))) := by
      rw [← hmap_N12]
      exact hcomp.congr' heq_ev.symm
    exact ENNReal.Tendsto.const_mul hlim_J (Or.inr ENNReal.ofReal_ne_top)
  have hlim_RHS1 : Tendsto (fun t : ℝ => ENNReal.ofReal (a ^ 2) * fisherInfo (P'.map (X₁ t)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (a ^ 2) * fisherInfo (P.map N₁))) := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [sq, mul_zero, ENNReal.ofReal_zero, zero_mul]
      exact tendsto_const_nhds
    · have hM6 := FisherInfoIneq.fisherInfo_gaussian_smoothing_tendsto P' N₁' W₁'
        hN₁' hW₁' hind_N1_W1 hW₁'law hpdf₁'
      have hlim_J : Tendsto (fun t : ℝ => fisherInfo (P'.map (X₁ t)))
          (𝓝[>] 0) (𝓝 (fisherInfo (P.map N₁))) := by
        rw [← hmap_N₁]
        exact hM6.comp (tendsto_mul_nhdsGT_zero ha_pos)
      exact ENNReal.Tendsto.const_mul hlim_J (Or.inr ENNReal.ofReal_ne_top)
  have hlim_RHS2 : Tendsto (fun t : ℝ => ENNReal.ofReal (b ^ 2) * fisherInfo (P'.map (X₂ t)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (b ^ 2) * fisherInfo (P.map N₂))) := by
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp only [sq, mul_zero, ENNReal.ofReal_zero, zero_mul]
      exact tendsto_const_nhds
    · have hM6 := FisherInfoIneq.fisherInfo_gaussian_smoothing_tendsto P' N₂' W₂'
        hN₂' hW₂' hind_N2_W2 hW₂'law hpdf₂'
      have hlim_J : Tendsto (fun t : ℝ => fisherInfo (P'.map (X₂ t)))
          (𝓝[>] 0) (𝓝 (fisherInfo (P.map N₂))) := by
        rw [← hmap_N₂]
        exact hM6.comp (tendsto_mul_nhdsGT_zero hb_pos)
      exact ENNReal.Tendsto.const_mul hlim_J (Or.inr ENNReal.ofReal_ne_top)
  have hlim_RHS : Tendsto (fun t : ℝ =>
        ENNReal.ofReal (a ^ 2) * fisherInfo (P'.map (X₁ t)) +
        ENNReal.ofReal (b ^ 2) * fisherInfo (P'.map (X₂ t)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (a ^ 2) * fisherInfo (P.map N₁) +
        ENNReal.ofReal (b ^ 2) * fisherInfo (P.map N₂))) :=
    hlim_RHS1.add hlim_RHS2
  exact le_of_tendsto_of_tendsto hlim_LHS hlim_RHS hsmoothed
