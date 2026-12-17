-- Prove2me | solution 1 for StateIndepNRM.eq_8
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T16:22:20.139863+00:00
-- url     : https://prove2.me/submissions/ad8b3758-1e4d-47a1-aa8b-4e0044012c6e

import Mathlib
import Definitions.hex_99.hex_ea.Def_StateIndepNRM_mtsPolicy

open MeasureTheory Set StateIndepNRM

private lemma stockoutTime_mem_Icc {N : ℕ} {Ω : Type} {T : ℝ} (hT : 0 < T)
    (l : ℝ → Fin N → ℝ) (X : Fin N → ℝ → Ω → ℕ) (ω : Ω) :
    stockoutTime T l X ω ∈ Icc 0 T := by
  unfold stockoutTime
  set S : Set ℝ := {t ∈ Icc 0 T | ∃ n, fluidStock T l n ≤ X n t ω} ∪ {T}
  have hT_mem : T ∈ S := Or.inr rfl
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro t (⟨ht, _⟩ | rfl)
    · exact ht.1
    · exact hT.le
  refine ⟨le_csInf ⟨T, hT_mem⟩ ?_, csInf_le hbdd hT_mem⟩
  rintro t (⟨ht, _⟩ | rfl)
  · exact ht.1
  · exact hT.le

private lemma productStockoutTime_mem_Icc {N : ℕ} {Ω : Type} {T : ℝ} (hT : 0 < T)
    (l : ℝ → Fin N → ℝ) (n : Fin N) (X : Fin N → ℝ → Ω → ℕ) (ω : Ω) :
    productStockoutTime T l n X ω ∈ Icc 0 T := by
  unfold productStockoutTime
  split_ifs with h
  · set S : Set ℝ := {t ∈ Icc 0 T | fluidStock T l n ≤ X n t ω}
    have hT_mem : T ∈ S := ⟨⟨hT.le, le_rfl⟩, h⟩
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    exact ⟨le_csInf ⟨T, hT_mem⟩ fun t ht => ht.1.1, csInf_le hbdd hT_mem⟩
  · exact ⟨hT.le, le_rfl⟩

private lemma stockoutTime_le_iff {N : ℕ} {Ω : Type} {T : ℝ} (hT : 0 < T)
    (l : ℝ → Fin N → ℝ) (X : Fin N → ℝ → Ω → ℕ)
    (hpath : ∀ n ω, IsCountingPath T (fun t => X n t ω))
    (ω : Ω) {u : ℝ} (hu : u ∈ Ico 0 T) :
    stockoutTime T l X ω ≤ u ↔ ∃ n, fluidStock T l n ≤ X n u ω := by
  unfold stockoutTime
  set S : Set ℝ := {t ∈ Icc 0 T | ∃ n, fluidStock T l n ≤ X n t ω} ∪ {T}
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro t (⟨ht, _⟩ | rfl)
    · exact ht.1
    · exact hT.le
  constructor
  · intro hle
    have hrc : ∀ n : Fin N, ∃ δ > 0, ∀ t, u ≤ t → t < u + δ → X n t ω = X n u ω := by
      intro n
      have hcont := (hpath n ω).rightCont u hu
      have hev : {t | X n t ω = X n u ω} ∈ nhdsWithin u (Ici u) :=
        hcont.eventually (discreteTopology_iff_singleton_mem_nhds.mp inferInstance (X n u ω))
      rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, fun t hut hlt => hball ⟨?_, hut⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hut)]
      linarith
    choose δ hδ_pos hδ_eq using hrc
    let F : Finset ℝ := insert (T - u) (Finset.univ.image δ)
    have hF_ne : F.Nonempty := ⟨T - u, Finset.mem_insert_self _ _⟩
    let ε : ℝ := F.inf' hF_ne id
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact sub_pos.mpr hu.2
      · rcases Finset.mem_image.mp hy' with ⟨n, _, rfl⟩
        exact hδ_pos n
    have hε_le_Tu : ε ≤ T - u := Finset.inf'_le id (Finset.mem_insert_self _ _)
    have hε_le_δ : ∀ n, ε ≤ δ n := fun n =>
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ n)))
    have hlt_inf : sInf S < u + ε := lt_of_le_of_lt hle (by linarith)
    obtain ⟨t, htS, ht_lt⟩ := (csInf_lt_iff hbdd ⟨T, Or.inr rfl⟩).mp hlt_inf
    rcases htS with ⟨ht_Icc, n, hn⟩ | rfl
    · refine ⟨n, ?_⟩
      by_cases htu : t ≤ u
      · exact le_trans hn ((hpath n ω).mono ht_Icc ⟨hu.1, hu.2.le⟩ htu)
      · have hut : u ≤ t := le_of_not_ge htu
        have ht_lt_δ : t < u + δ n := lt_of_lt_of_le ht_lt (by linarith [hε_le_δ n])
        rwa [hδ_eq n t hut ht_lt_δ] at hn
    · linarith
  · rintro ⟨n, hn⟩
    exact csInf_le hbdd (Or.inl ⟨⟨hu.1, hu.2.le⟩, n, hn⟩)

private lemma productStockoutTime_le_iff {N : ℕ} {Ω : Type} {T : ℝ} (hT : 0 < T)
    (l : ℝ → Fin N → ℝ) (n : Fin N) (X : Fin N → ℝ → Ω → ℕ)
    (hpath : ∀ n ω, IsCountingPath T (fun t => X n t ω))
    (ω : Ω) {u : ℝ} (hu : u ∈ Ico 0 T) :
    productStockoutTime T l n X ω ≤ u ↔ fluidStock T l n ≤ X n u ω := by
  unfold productStockoutTime
  constructor
  · intro hle
    by_cases hT_cond : fluidStock T l n ≤ X n T ω
    · simp only [hT_cond, ↓reduceIte] at hle
      set S : Set ℝ := {t ∈ Icc 0 T | fluidStock T l n ≤ X n t ω}
      have hT_mem : T ∈ S := ⟨⟨hT.le, le_rfl⟩, hT_cond⟩
      have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
      have hcont := (hpath n ω).rightCont u hu
      have hev : {t | X n t ω = X n u ω} ∈ nhdsWithin u (Ici u) :=
        hcont.eventually (discreteTopology_iff_singleton_mem_nhds.mp inferInstance (X n u ω))
      rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
      have hlt_inf : sInf S < u + δ := lt_of_le_of_lt hle (by linarith)
      obtain ⟨t, ⟨ht_Icc, hnt⟩, ht_lt⟩ := (csInf_lt_iff hbdd ⟨T, hT_mem⟩).mp hlt_inf
      by_cases htu : t ≤ u
      · exact le_trans hnt ((hpath n ω).mono ht_Icc ⟨hu.1, hu.2.le⟩ htu)
      · have hut : u ≤ t := le_of_not_ge htu
        have heq : X n t ω = X n u ω := hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hut)]; linarith, hut⟩
        rwa [heq] at hnt
    · simp only [hT_cond, ↓reduceIte] at hle
      linarith [hu.2]
  · intro hn
    have hT_cond : fluidStock T l n ≤ X n T ω :=
      le_trans hn ((hpath n ω).mono ⟨hu.1, hu.2.le⟩ ⟨hT.le, le_rfl⟩ hu.2.le)
    simp only [hT_cond, ↓reduceIte]
    set S : Set ℝ := {t ∈ Icc 0 T | fluidStock T l n ≤ X n t ω}
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    exact csInf_le hbdd ⟨⟨hu.1, hu.2.le⟩, hn⟩

private lemma measurable_stockoutTime {N : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {T : ℝ} (hT : 0 < T) (l : ℝ → Fin N → ℝ)
    (𝓕 : Filtration (Icc (0 : ℝ) T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (P : Measure Ω) (hX : IsPoissonDemand T l 𝓕 X P) :
    Measurable (stockoutTime T l X) := by
  refine measurable_of_Iic fun u => ?_
  by_cases hu0 : u < 0
  · have hempty : stockoutTime T l X ⁻¹' Iic u = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      linarith [(stockoutTime_mem_Icc hT l X ω).1]
    rw [hempty]
    exact MeasurableSet.empty
  · push Not at hu0
    by_cases huT : T ≤ u
    · have huniv : stockoutTime T l X ⁻¹' Iic u = univ := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact le_trans (stockoutTime_mem_Icc hT l X ω).2 huT
      rw [huniv]
      exact MeasurableSet.univ
    · push Not at huT
      have hu : u ∈ Ico 0 T := ⟨hu0, huT⟩
      have hset : stockoutTime T l X ⁻¹' Iic u =
          ⋃ n : Fin N, {ω | fluidStock T l n ≤ X n u ω} := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_iUnion]
        exact stockoutTime_le_iff hT l X hX.path ω hu
      rw [hset]
      refine MeasurableSet.iUnion fun n => ?_
      have hmeas_n : Measurable (fun ω => X n u ω) :=
        ((hX.adapted n ⟨u, hu.1, hu.2.le⟩).mono (𝓕.le ⟨u, hu.1, hu.2.le⟩)).measurable
      exact hmeas_n measurableSet_Ici

private lemma measurable_productStockoutTime {N : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {T : ℝ} (hT : 0 < T) (l : ℝ → Fin N → ℝ) (n : Fin N)
    (𝓕 : Filtration (Icc (0 : ℝ) T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (P : Measure Ω) (hX : IsPoissonDemand T l 𝓕 X P) :
    Measurable (productStockoutTime T l n X) := by
  refine measurable_of_Iic fun u => ?_
  by_cases hu0 : u < 0
  · have hempty : productStockoutTime T l n X ⁻¹' Iic u = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      linarith [(productStockoutTime_mem_Icc hT l n X ω).1]
    rw [hempty]
    exact MeasurableSet.empty
  · push Not at hu0
    by_cases huT : T ≤ u
    · have huniv : productStockoutTime T l n X ⁻¹' Iic u = univ := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact le_trans (productStockoutTime_mem_Icc hT l n X ω).2 huT
      rw [huniv]
      exact MeasurableSet.univ
    · push Not at huT
      have hu : u ∈ Ico 0 T := ⟨hu0, huT⟩
      have hset : productStockoutTime T l n X ⁻¹' Iic u =
          {ω | fluidStock T l n ≤ X n u ω} := by
        ext ω
        simp only [mem_preimage, mem_Iic]
        exact productStockoutTime_le_iff hT l n X hX.path ω hu
      rw [hset]
      have hmeas_n : Measurable (fun ω => X n u ω) :=
        ((hX.adapted n ⟨u, hu.1, hu.2.le⟩).mono (𝓕.le ⟨u, hu.1, hu.2.le⟩)).measurable
      exact hmeas_n measurableSet_Ici

theorem solution {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ) (hl : IsDetOptimal I l)
    {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration (Icc (0 : ℝ) I.T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (hX : IsPoissonDemand I.T l 𝓕 X P) :
    ∫ ω, max (I.T - stockoutTime I.T l X ω) 0 ∂P ≤
      ∑ n, ∫ ω, max (I.T - productStockoutTime I.T l n X ω) 0 ∂P := by
  have hτ_int : Integrable (fun ω => max (I.T - stockoutTime I.T l X ω) 0) P := by
    have hmeas : Measurable (fun ω => max (I.T - stockoutTime I.T l X ω) 0) :=
      (measurable_const.sub (measurable_stockoutTime I.T_pos l 𝓕 X P hX)).max measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable I.T
      (Filter.Eventually.of_forall fun ω => ?_)
    have hmem := stockoutTime_mem_Icc I.T_pos l X ω
    have h1 : 0 ≤ I.T - stockoutTime I.T l X ω := sub_nonneg.mpr hmem.2
    rw [max_eq_left h1, Real.norm_of_nonneg h1]
    linarith [hmem.1]
  have hτn_int : ∀ n, Integrable (fun ω => max (I.T - productStockoutTime I.T l n X ω) 0) P := by
    intro n
    have hmeas : Measurable (fun ω => max (I.T - productStockoutTime I.T l n X ω) 0) :=
      (measurable_const.sub (measurable_productStockoutTime I.T_pos l n 𝓕 X P hX)).max
        measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable I.T
      (Filter.Eventually.of_forall fun ω => ?_)
    have hmem := productStockoutTime_mem_Icc I.T_pos l n X ω
    have h1 : 0 ≤ I.T - productStockoutTime I.T l n X ω := sub_nonneg.mpr hmem.2
    rw [max_eq_left h1, Real.norm_of_nonneg h1]
    linarith [hmem.1]
  rw [← integral_finsetSum _ fun n _ => hτn_int n]
  refine integral_mono hτ_int (integrable_finsetSum _ fun n _ => hτn_int n) fun ω => ?_
  set τ : ℝ := stockoutTime I.T l X ω
  have hτ_mem : τ ∈ Icc 0 I.T := stockoutTime_mem_Icc I.T_pos l X ω
  by_cases hτT : τ = I.T
  · rw [hτT, sub_self, max_self]
    exact Finset.sum_nonneg fun n _ => le_max_right _ _
  · have hτ_lt : τ < I.T := lt_of_le_of_ne hτ_mem.2 hτT
    have hτ_Ico : τ ∈ Ico 0 I.T := ⟨hτ_mem.1, hτ_lt⟩
    obtain ⟨n, hn⟩ := (stockoutTime_le_iff I.T_pos l X hX.path ω hτ_Ico).mp le_rfl
    have hτn_le : productStockoutTime I.T l n X ω ≤ τ :=
      (productStockoutTime_le_iff I.T_pos l n X hX.path ω hτ_Ico).mpr hn
    have hle_n : max (I.T - τ) 0 ≤ max (I.T - productStockoutTime I.T l n X ω) 0 :=
      max_le_max (sub_le_sub_left hτn_le I.T) le_rfl
    exact le_trans hle_n
      (Finset.single_le_sum (f := fun m => max (I.T - productStockoutTime I.T l m X ω) 0)
        (fun m _ => le_max_right _ _) (Finset.mem_univ n))
