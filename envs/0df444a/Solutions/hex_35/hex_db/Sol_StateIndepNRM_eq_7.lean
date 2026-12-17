-- Prove2me | solution 1 for StateIndepNRM.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T16:23:51.446219+00:00
-- url     : https://prove2.me/submissions/1a91cfa6-6136-4af5-bcb9-b4abf7ba6f70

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
      exact hmeas_n (measurableSet_Ici)

theorem solution {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ) (hl : IsDetOptimal I l)
    (rBar : ℝ) (hrBar : 0 < rBar)
    (hrl : ∀ t ∈ Icc 0 I.T, I.revRate t (l t) ≤ rBar)
    {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration (Icc (0 : ℝ) I.T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (hX : IsPoissonDemand I.T l 𝓕 X P) :
    mtsDelta I l P X = ∫ ω, (∫ t in stockoutTime I.T l X ω..I.T, I.revRate t (l t)) ∂P ∧
    ∫ ω, (∫ t in stockoutTime I.T l X ω..I.T, I.revRate t (l t)) ∂P ≤
      rBar * ∫ ω, max (I.T - stockoutTime I.T l X ω) 0 ∂P := by
  let τ : Ω → ℝ := stockoutTime I.T l X
  have hτ_mem : ∀ ω, τ ω ∈ Icc 0 I.T := stockoutTime_mem_Icc I.T_pos l X
  have hτ_meas : Measurable τ := measurable_stockoutTime I.T_pos l 𝓕 X P hX
  -- F(u) = ∫₀ᵘ R_t(l t) dt is continuous on [0, T], hence bounded and measurable on [0, T]
  let F : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, I.revRate t (l t)
  have hF_cont : ContinuousOn F (Icc 0 I.T) := by
    have hint_Icc : IntegrableOn (fun t => I.revRate t (l t)) (uIcc 0 I.T) volume := by
      rw [uIcc_of_le I.T_pos.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le I.T_pos.le).mp hl.feasible.rev_integrable
    have h1 := intervalIntegral.continuousOn_primitive_interval hint_Icc
    rwa [uIcc_of_le I.T_pos.le] at h1
  have hF_bdd : ∃ C, ∀ u ∈ Icc 0 I.T, ‖F u‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
    exact ⟨C, fun u hu => hC u hu⟩
  rcases hF_bdd with ⟨C, hC⟩
  have hFτ_meas : Measurable (fun ω => F (τ ω)) := by
    let τ_sub : Ω → Icc (0 : ℝ) I.T := fun ω => ⟨τ ω, hτ_mem ω⟩
    have hτ_sub_meas : Measurable τ_sub := hτ_meas.subtype_mk
    have hF_sub_cont : Continuous (fun u : Icc (0 : ℝ) I.T => F u.1) :=
      continuousOn_iff_continuous_domRestrict.mp hF_cont
    exact hF_sub_cont.measurable.comp hτ_sub_meas
  have hFτ_int : Integrable (fun ω => F (τ ω)) P :=
    Integrable.of_bound hFτ_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => hC (τ ω) (hτ_mem ω))
  -- For every ω, ∫_{τ ω}^T r*_t dt = detValue I l - F (τ ω)
  have hsplit : ∀ ω, ∫ t in τ ω..I.T, I.revRate t (l t) = detValue I l - F (τ ω) := by
    intro ω
    have h1 : IntervalIntegrable (fun t => I.revRate t (l t)) volume 0 (τ ω) :=
      hl.feasible.rev_integrable.mono_set (uIcc_subset_uIcc_left
        (by simpa [uIcc_of_le I.T_pos.le] using hτ_mem ω))
    have h2 : IntervalIntegrable (fun t => I.revRate t (l t)) volume (τ ω) I.T :=
      hl.feasible.rev_integrable.mono_set (uIcc_subset_uIcc_right
        (by simpa [uIcc_of_le I.T_pos.le] using hτ_mem ω))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    change F (τ ω) + ∫ t in τ ω..I.T, I.revRate t (l t) = detValue I l at hadd
    linarith
  have htail_int : Integrable (fun ω => ∫ t in τ ω..I.T, I.revRate t (l t)) P := by
    simp_rw [hsplit]
    exact (integrable_const (detValue I l)).sub hFτ_int
  have hpart1 : mtsDelta I l P X = ∫ ω, (∫ t in τ ω..I.T, I.revRate t (l t)) ∂P := by
    unfold mtsDelta
    simp_rw [hsplit]
    rw [integral_sub (integrable_const (detValue I l)) hFτ_int]
    simp [F, τ]
  -- Part 2: pointwise bound ∫_{τ ω}^T r*_t dt ≤ rBar * max (T - τ ω) 0
  have hmax_meas : Measurable (fun ω => max (I.T - τ ω) 0) :=
    (measurable_const.sub hτ_meas).max measurable_const
  have hmax_int : Integrable (fun ω => max (I.T - τ ω) 0) P := by
    refine Integrable.of_bound hmax_meas.aestronglyMeasurable I.T
      (Filter.Eventually.of_forall fun ω => ?_)
    have h1 : 0 ≤ I.T - τ ω := sub_nonneg.mpr (hτ_mem ω).2
    have h2 : I.T - τ ω ≤ I.T := by linarith [(hτ_mem ω).1]
    rw [max_eq_left h1, Real.norm_of_nonneg h1]
    exact h2
  have hpart2 : ∫ ω, (∫ t in τ ω..I.T, I.revRate t (l t)) ∂P ≤
      rBar * ∫ ω, max (I.T - τ ω) 0 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono htail_int (hmax_int.const_mul rBar) fun ω => ?_
    have h2 : IntervalIntegrable (fun t => I.revRate t (l t)) volume (τ ω) I.T :=
      hl.feasible.rev_integrable.mono_set (uIcc_subset_uIcc_right
        (by simpa [uIcc_of_le I.T_pos.le] using hτ_mem ω))
    have hle := intervalIntegral.integral_mono_on (hτ_mem ω).2 h2 intervalIntegrable_const
      fun t ht => hrl t ⟨le_trans (hτ_mem ω).1 ht.1, ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
      ← max_eq_left (sub_nonneg.mpr (hτ_mem ω).2)] at hle
    exact hle
  exact ⟨hpart1, hpart2⟩
