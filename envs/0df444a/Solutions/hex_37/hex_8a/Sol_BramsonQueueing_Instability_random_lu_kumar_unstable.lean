-- Prove2me | solution 1 for BramsonQueueing.Instability.random_lu_kumar_unstable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:16:11.225606+00:00
-- url     : https://prove2.me/submissions/df203412-6232-4509-8100-365559102353

import Mathlib
import Definitions.hex_90.hex_f2.Def_BramsonQueueing_Instability_LuKumarRun
import Theorems.hex_4d.hex_db.Thm_BramsonQueueing_Instability_departure_rate_bound
import Theorems.hex_09.hex_1a.Thm_ProcessingNetworks_Stability_arrival_process_slln

open MeasureTheory ProbabilityTheory Filter BramsonQueueing.Instability
open scoped ENNReal NNReal

namespace BQ2_MAIN

lemma comap_le_bot_of_subsingleton {Ω β : Type*} [MeasurableSpace β] [Subsingleton β]
    (f : Ω → β) : MeasurableSpace.comap f (inferInstance : MeasurableSpace β) ≤ ⊥ := by
  intro s hs
  obtain ⟨t, -, rfl⟩ := hs
  rw [MeasurableSpace.measurableSet_bot_iff]
  rcases t.eq_empty_or_nonempty with h | ⟨b, hb⟩
  · left; simp [h]
  · right
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    rwa [Subsingleton.elim (f ω) b]

lemma iIndep_of_bot_except {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [DecidableEq ι] (m : ι → MeasurableSpace Ω) (i₀ : ι) (h : ∀ i, i ≠ i₀ → m i ≤ ⊥) :
    iIndep m μ := by
  rw [iIndep_iff]
  intro s f hf
  by_cases hE : ∃ i ∈ s, i ≠ i₀ ∧ f i = ∅
  · obtain ⟨i, his, -, hi⟩ := hE
    have h1 : (⋂ j ∈ s, f j) = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro x hx
      have := Set.mem_iInter₂.1 hx i his
      rwa [hi] at this
    rw [h1, measure_empty]
    symm
    exact Finset.prod_eq_zero his (by rw [hi, measure_empty])
  · push Not at hE
    have huniv : ∀ i ∈ s, i ≠ i₀ → f i = Set.univ := by
      intro i his hne
      have hm := h i hne _ (hf i his)
      rw [MeasurableSpace.measurableSet_bot_iff] at hm
      rcases hm with hm | hm
      · exact absurd hm (hE i his hne).ne_empty
      · exact hm
    by_cases hi₀ : i₀ ∈ s
    · have h1 : (⋂ j ∈ s, f j) = f i₀ := by
        ext x
        simp only [Set.mem_iInter]
        constructor
        · intro hx; exact hx i₀ hi₀
        · intro hx j hj
          by_cases hji : j = i₀
          · subst hji; exact hx
          · rw [huniv j hj hji]; trivial
      rw [h1, Finset.prod_eq_single i₀]
      · intro j hj hji
        rw [huniv j hj hji, measure_univ]
      · intro h; exact absurd hi₀ h
    · have h1 : (⋂ j ∈ s, f j) = Set.univ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_univ, iff_true]
        intro j hj
        rw [huniv j hj (fun h => hi₀ (h ▸ hj))]; trivial
      rw [h1, measure_univ, Finset.prod_eq_one]
      intro j hj
      rw [huniv j hj (fun h => hi₀ (h ▸ hj)), measure_univ]

lemma tendsto_real_of_nat {f : ℝ → ℕ} (hf : Monotone f) {L : ℝ}
    (h : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (nhds L)) :
    Tendsto (fun t : ℝ => (f t : ℝ) / t) atTop (nhds L) := by
  have hlo : Tendsto (fun t : ℝ => ((f (⌊t⌋₊ : ℝ) : ℝ) / (⌊t⌋₊ : ℕ)) * ((⌊t⌋₊ : ℝ) / t))
      atTop (nhds (L * 1)) :=
    (h.comp tendsto_nat_floor_atTop).mul tendsto_nat_floor_div_atTop
  have hhi : Tendsto (fun t : ℝ => ((f (⌈t⌉₊ : ℝ) : ℝ) / (⌈t⌉₊ : ℕ)) * ((⌈t⌉₊ : ℝ) / t))
      atTop (nhds (L * 1)) :=
    (h.comp tendsto_nat_ceil_atTop).mul tendsto_nat_ceil_div_atTop
  rw [mul_one] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hfl : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by
      have : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
      exact_mod_cast this
    have htpos : 0 < t := by linarith
    rw [div_mul_div_comm, mul_comm ((⌊t⌋₊ : ℕ) : ℝ) t, ← div_mul_div_comm,
      div_self (by positivity), mul_one]
    apply div_le_div_of_nonneg_right _ htpos.le
    exact_mod_cast hf (Nat.floor_le htpos.le)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := by linarith
    have hcl : (0 : ℝ) < (⌈t⌉₊ : ℝ) := by
      have : 0 < ⌈t⌉₊ := Nat.ceil_pos.2 htpos
      exact_mod_cast this
    rw [div_mul_div_comm, mul_comm ((⌈t⌉₊ : ℕ) : ℝ) t, ← div_mul_div_comm,
      div_self hcl.ne', mul_one]
    apply div_le_div_of_nonneg_right _ htpos.le
    exact_mod_cast hf (Nat.le_ceil t)

lemma arrival_slln {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {d : LuKumarParameters} (p : LuKumarPrimitives Ω d) :
    ∀ᵐ ω, Tendsto (fun t : ℝ => (p.A t ω : ℝ) / t) atTop (nhds 1) := by
  let E : Fin 1 → ℝ → Ω → ℕ := fun _ => p.A
  let lam : Fin 1 → ℝ≥0 := fun _ => 1
  let v : Fin 0 → ℕ → Ω → ℝ := fun j => j.elim0
  let φ : Fin 0 → ℕ → Ω → Fin 1 → ℕ := fun j => j.elim0
  let m : Fin 0 → ℝ := fun j => j.elim0
  let Γ : Fin 0 → Fin 1 → ℝ := fun j => j.elim0
  let Psi : Fin 0 → ℕ → Ω → ℝ × (Fin 1 → ℕ) := fun j => j.elim0
  let N0 : Fin 0 → ℕ := fun j => j.elim0
  have hB : ProcessingNetworks.Stability.BaselineAssumptions 1 0 N0 E lam v φ m Γ Psi := by
    refine
      { poisson := fun _ => p.poisson
        arrivals_indep := iIndep.of_subsingleton
        no_arrival_iff_zero_rate := fun i h => by simp [lam] at h
        processing_iid := fun j => j.elim0
        processing_positive := fun j => j.elim0
        mean_service_time := fun j => j.elim0
        mean_output := fun j => j.elim0
        phase_type := fun j => j.elim0
        mutual_independence := ?_ }
    apply iIndep_of_bot_except _ (1 : Fin 3)
    intro i hi
    fin_cases i
    · exact comap_le_bot_of_subsingleton _
    · exact absurd rfl hi
    · exact comap_le_bot_of_subsingleton _
  have h := ProcessingNetworks.Stability.arrival_process_slln hB 0
  have hS : {ω | Tendsto (fun t : ℝ => (p.A t ω : ℝ) / t) atTop (nhds 1)}
      = {ω | Tendsto (fun n : ℕ => (p.A n ω : ℝ) / n) atTop (nhds 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h'
      exact h'.comp tendsto_natCast_atTop_atTop
    · intro h'
      exact tendsto_real_of_nat (p.poisson.2.1 ω) h'
  have hmeas : MeasurableSet {ω | Tendsto (fun t : ℝ => (p.A t ω : ℝ) / t) atTop (nhds 1)} := by
    rw [hS]
    refine measurableSet_tendsto _ (fun n => ?_)
    have hm : Measurable (fun ω => p.A n ω) :=
      p.arrival_measurable.comp (measurable_const.prodMk measurable_id)
    exact (measurable_from_top.comp hm).div_const _
  have h1 : ℙ {ω | Tendsto (fun t : ℝ => (p.A t ω : ℝ) / t) atTop (nhds 1)} = 1 := by
    simpa [E, lam] using h
  rw [ae_iff, ← Set.compl_ofPred, prob_compl_eq_zero_iff hmeas]
  exact h1

end BQ2_MAIN

theorem solution
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {d : LuKumarParameters} {p : LuKumarPrimitives Ω d}
    (runs : ∀ z₀ : Fin 4 → ℕ, LuKumarRun p z₀)
    (h : 1 < d.m 1 + d.m 3) :
    ∃ z₀ : Fin 4 → ℕ, 0 < ℙ {ω | Tendsto
      (fun t : ℝ => ∑ k : Fin 4, ((runs z₀).Z t ω k : ℝ)) atTop atTop} := by
  refine ⟨0, ?_⟩
  set r := runs 0
  have hM : 0 < d.m 1 + d.m 3 := by linarith
  set c : ℝ := 1 - 1 / (d.m 1 + d.m 3) with hc
  have hcpos : 0 < c := by
    rw [hc, sub_pos, div_lt_one hM]; exact h
  have hall : ∀ᵐ ω, Tendsto
      (fun t : ℝ => ∑ k : Fin 4, (r.Z t ω k : ℝ)) atTop atTop := by
    filter_upwards [BQ2_MAIN.arrival_slln p, departure_rate_bound r, r.dynamics]
      with ω hA hD hdyn
    obtain ⟨T, hT0, hT⟩ := hD (c / 4) (by positivity)
    have hcons := hdyn.2.2.2.2.1
    have hsum : ∀ t : ℝ, 0 ≤ t →
        ∑ k : Fin 4, (r.Z t ω k : ℝ) = (p.A t ω : ℝ) - (departures r.toQueueingPaths t ω : ℝ) := by
      intro t ht
      have h0 := hcons t ht 0
      have h1 := hcons t ht 1
      have h2 := hcons t ht 2
      have h3 := hcons t ht 3
      simp only [classArrivals, Pi.zero_apply, zero_add] at h0 h1 h2 h3
      simp at h0 h1 h2 h3
      simp only [departures, Fin.sum_univ_four]
      have e0 : (r.Z t ω 0 : ℝ) + r.C 0 t ω = p.A t ω := by exact_mod_cast h0
      have e1 : (r.Z t ω 1 : ℝ) + r.C 1 t ω = r.C 0 t ω := by exact_mod_cast h1
      have e2 : (r.Z t ω 2 : ℝ) + r.C 2 t ω = r.C 1 t ω := by exact_mod_cast h2
      have e3 : (r.Z t ω 3 : ℝ) + r.C 3 t ω = r.C 2 t ω := by exact_mod_cast h3
      linarith
    have hAev : ∀ᶠ t in atTop, 1 - c / 4 < (p.A t ω : ℝ) / t :=
      hA.eventually (lt_mem_nhds (by linarith))
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_id.const_mul_atTop (by positivity : (0:ℝ) < c / 2)))
    filter_upwards [hAev, eventually_ge_atTop (max T 1)] with t hAt ht
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have htpos : 0 < t := by linarith
    have hDt := hT t (le_trans (le_max_left _ _) ht) htpos
    rw [hsum t htpos.le]
    have hA' : (1 - c / 4) * t < (p.A t ω : ℝ) := by
      rwa [lt_div_iff₀ htpos] at hAt
    have hD' : (departures r.toQueueingPaths t ω : ℝ) ≤ (1 / (d.m 1 + d.m 3) + c / 4) * t := by
      rwa [div_le_iff₀ htpos] at hDt
    simp only [id]
    nlinarith
  have hS : ℙ {ω | ¬ Tendsto
      (fun t : ℝ => ∑ k : Fin 4, (r.Z t ω k : ℝ)) atTop atTop} = 0 := ae_iff.1 hall
  have h1 := measure_univ_le_add_compl (μ := (ℙ : Measure Ω))
    {ω | Tendsto (fun t : ℝ => ∑ k : Fin 4, (r.Z t ω k : ℝ)) atTop atTop}
  rw [Set.compl_ofPred, hS, add_zero, measure_univ] at h1
  exact lt_of_lt_of_le zero_lt_one h1
