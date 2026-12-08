-- Prove2me | solution 1 for BOLDSelect.Balance.pics_on_consistency_event_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:22:29.792923+00:00
-- url     : https://prove2.me/submissions/089b1ebc-d2d2-4453-98b3-6e01aab7f62a

import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma nc_sampleCount_succ {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) (x : Fin M) :
    sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma nc_count_meas {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Fin M)
    (hXm : ∀ n, Measurable (X n)) (n : ℕ) (x : Fin M) :
    Measurable (fun ω => sampleCount (fun m => X m ω) n x) := by
  induction n with
  | zero => simp only [sampleCount, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
            exact measurable_const
  | succ n ih =>
    have e : (fun ω => sampleCount (fun m => X m ω) (n + 1) x) =
        fun ω => sampleCount (fun m => X m ω) n x + if X n ω = x then 1 else 0 :=
      funext fun ω => nc_sampleCount_succ _ n x
    rw [e]
    exact ih.add (Measurable.ite (hXm n (measurableSet_singleton x)) measurable_const
      measurable_const)

lemma nc_mean_meas {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (W : Fin M → ℕ → Ω → ℝ)
    (hWm : ∀ x k, Measurable (W x k)) (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (θ0 : Fin M → ℝ) (n : ℕ) (x : Fin M) :
    Measurable (fun ω => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n x) := by
  set F : Ω × ℕ → ℝ := fun p =>
    if p.2 = 0 then θ0 x else (∑ k ∈ Finset.range p.2, W x k p.1) / (p.2 : ℝ) with hF
  have hFm : Measurable F := by
    apply measurable_from_prod_countable_left
    intro K
    simp only [hF]
    split_ifs
    · exact measurable_const
    · exact (Finset.measurable_sum _ fun k _ => hWm x k).div_const _
  have e : (fun ω => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n x) =
      F ∘ fun ω => (ω, sampleCount (fun m => X m ω) n x) := by
    funext ω; simp only [Function.comp, hF]; rfl
  rw [e]
  exact hFm.comp (measurable_id.prodMk (nc_count_meas X hXm n x))

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (W : Fin M → ℕ → Ω → ℝ) (hWm : ∀ x k, Measurable (W x k))
    (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n)) (θ0 : Fin M → ℝ)
    (μ : Fin M → ℝ) (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hlln : ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ)) atTop (𝓝 (μ x))) :
    Tendsto (fun n => P ({ω | xstar ∉
      argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)} ∩
      {ω | ∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop}))
      atTop (𝓝 0) := by
  classical
  set C : Set Ω := {ω | ∀ x : Fin M,
    Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop} with hCdef
  have hmono : ∀ ω x, Monotone (fun n => sampleCount (fun m => X m ω) n x) := by
    intro ω x a b hab
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
  have hCm : MeasurableSet C := by
    have e : C = ⋂ x : Fin M, ⋂ K : ℕ, ⋃ n : ℕ,
        {ω | K ≤ sampleCount (fun m => X m ω) n x} := by
      ext ω
      simp only [hCdef, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
      exact forall_congr' fun x => Filter.tendsto_atTop_atTop_iff_of_monotone (hmono ω x)
    rw [e]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun K => MeasurableSet.iUnion fun n =>
      (nc_count_meas X hXm n x) (measurableSet_Ici (a := K))
  set E : ℕ → Set Ω := fun n => {ω | xstar ∉
    argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)} ∩ C with hEdef
  have hEm : ∀ n, MeasurableSet (E n) := by
    intro n
    have e : {ω | xstar ∉
        argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)} =
        ⋃ z, {ω | sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n xstar <
          sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n z} := by
      ext ω
      simp only [Set.mem_setOf_eq, argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_iUnion, not_forall, not_le]
    simp only [hEdef]
    rw [e]
    exact (MeasurableSet.iUnion fun z => measurableSet_lt (nc_mean_meas W hWm X hXm θ0 n xstar)
      (nc_mean_meas W hWm X hXm θ0 n z)).inter hCm
  have hgood : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
    filter_upwards [hlln] with ω hl
    by_cases hc : ω ∈ C
    · have hc' : ∀ x, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop := hc
      have ht : ∀ x, Tendsto (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n x)
          atTop (𝓝 (μ x)) := fun x => sampleMean_tendsto θ0 _ _ x (μ x) (hl x) (hc' x)
      have hall : ∀ᶠ n in atTop, ∀ z, z ≠ xstar →
          sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n z <
            sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n xstar := by
        rw [Filter.eventually_all]; intro z
        by_cases hz : z = xstar
        · exact Eventually.of_forall fun n h => absurd hz h
        · filter_upwards [(ht z).eventually_lt (ht xstar) (hxstar z hz)] with n hn _ using hn
      filter_upwards [hall] with n hn hE
      apply hE.1
      simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro z
      by_cases hz : z = xstar
      · rw [hz]
      · exact (hn z hz).le
    · exact Eventually.of_forall fun n hE => hc hE.2
  set B : ℕ → Set Ω := fun n => ⋃ m ≥ n, E m with hBdef
  have hBm : ∀ n, NullMeasurableSet (B n) P := fun n =>
    (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hEm m).nullMeasurableSet
  have hBanti : Antitone B := by
    intro a b hab ω hω
    simp only [hBdef, Set.mem_iUnion] at hω ⊢
    obtain ⟨m, hm, h⟩ := hω
    exact ⟨m, hab.trans hm, h⟩
  have hT := tendsto_measure_iInter_atTop hBm hBanti ⟨0, measure_ne_top P _⟩
  have hnull : P (⋂ n, B n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hgood)
    intro ω hω
    simp only [Set.mem_iInter, hBdef, Set.mem_iUnion] at hω
    simp only [Set.mem_setOf_eq]
    intro hev
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
    obtain ⟨m, hm, h⟩ := hω n0
    exact hn0 m hm h
  rw [hnull] at hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun n => zero_le) ?_
  intro n
  exact measure_mono (Set.subset_biUnion_of_mem (u := E) (le_refl n))
