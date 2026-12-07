-- Prove2me | solution 1 for StaticProphetSec.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T18:29:03.263271+00:00
-- url     : https://prove2.me/submissions/34cb87a9-34e4-439f-864b-6cbae4021b19

import Mathlib
import Definitions.hex_6c.hex_19.Def_StaticProphetSec_prophet
import Definitions.hex_c5.hex_b7.Def_StaticProphetSec_lpValue
import Definitions.hex_ed.hex_81.Def_StaticProphetSec_U
import Theorems.hex_5c.hex_c0.Thm_RiskFunctionals_StochDominance_quantile_transform

open MeasureTheory StaticProphetSec RiskFunctionals.StochDominance
open scoped ENNReal Topology

private lemma isProbabilityMeasure_volume_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

private lemma map_quantileFunction_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (quantileFunction ν) = ν := by
  have := isProbabilityMeasure_volume_Icc
  exact quantile_transform ν (volume.restrict (Set.Icc (0 : ℝ) 1)) id measurable_id
    (by simp [Measure.map_id])

private lemma aemeasurable_quantileFunction (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    AEMeasurable (quantileFunction ν) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  by_contra h
  have h0 : (volume.restrict (Set.Icc (0 : ℝ) 1)).map (quantileFunction ν) = 0 :=
    Measure.map_of_not_aemeasurable h
  rw [map_quantileFunction_eq ν] at h0
  have h1 : ν Set.univ = 1 := measure_univ
  rw [h0] at h1
  simp at h1

private lemma lintegral_quantile_Ioo (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in Set.Ioo (0 : ℝ) 1, f (quantileFunction ν z) = ∫⁻ v, f v ∂ν := by
  have hcongr : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [hcongr, ← lintegral_map' hf.aemeasurable (aemeasurable_quantileFunction ν),
    map_quantileFunction_eq ν]

private lemma quantile_set_nonempty (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {z : ℝ} (hz1 : z < 1) :
    {u : ℝ | z ≤ distributionFunction ν u}.Nonempty := by
  have hmono : Monotone (fun m : ℕ => Set.Iic (m : ℝ)) :=
    fun a b hab => Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hab)
  have hunion : (⋃ m : ℕ, Set.Iic (m : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge x
  have htend : Filter.Tendsto (fun m : ℕ => ν (Set.Iic (m : ℝ))) Filter.atTop (𝓝 (ν Set.univ)) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  rw [measure_univ] at htend
  have htendReal : Filter.Tendsto (fun m : ℕ => distributionFunction ν (m : ℝ))
      Filter.atTop (𝓝 1) := by
    have hcont : ContinuousAt ENNReal.toReal (1 : ℝ≥0∞) :=
      ENNReal.continuousAt_toReal ENNReal.one_ne_top
    exact (hcont.tendsto.comp htend).congr (fun m => by simp [distributionFunction, measureReal_def])
  have hev : ∀ᶠ m : ℕ in Filter.atTop, z < distributionFunction ν (m : ℝ) :=
    htendReal.eventually (Ioi_mem_nhds hz1)
  rcases hev.exists with ⟨m, hm⟩
  exact ⟨(m : ℝ), hm.le⟩

private lemma quantile_set_lowerBound (ν : Measure ℝ) (hν : ν (Set.Iio 0) = 0)
    {z : ℝ} (hz0 : 0 < z) :
    0 ∈ lowerBounds {u : ℝ | z ≤ distributionFunction ν u} := by
  intro u hu
  by_contra hlt
  push Not at hlt
  have hsub : Set.Iic u ⊆ Set.Iio 0 := fun x hx => lt_of_le_of_lt hx hlt
  have hmeas : ν (Set.Iic u) = 0 := measure_mono_null hsub hν
  have h0 : distributionFunction ν u = 0 := by
    simp [distributionFunction, measureReal_def, hmeas]
  have : z ≤ 0 := h0 ▸ hu
  linarith

private lemma quantileFunction_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Iio 0) = 0) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 ≤ quantileFunction ν z :=
  le_csInf (quantile_set_nonempty ν hz1) (quantile_set_lowerBound ν hν hz0)

private lemma quantileFunction_mono (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Iio 0) = 0) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (h12 : z₁ ≤ z₂) (hz₂ : z₂ < 1) :
    quantileFunction ν z₁ ≤ quantileFunction ν z₂ :=
  csInf_le_csInf ⟨0, quantile_set_lowerBound ν hν hz₁⟩ (quantile_set_nonempty ν hz₂)
    (fun _ hu => le_trans h12 hu)

private lemma bathtub_ineq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Iio 0) = 0)
    (X : Ω → ℝ) (hX : Measurable X) (hmap : P.map X = ν)
    (A : Set Ω) (_hA : MeasurableSet A) :
    ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P ≤
      ∫⁻ z in Set.Ioo (1 - P.real A) 1, ENNReal.ofReal (quantileFunction ν z) := by
  set x := P.real A
  have hx0 : 0 ≤ x := measureReal_nonneg
  have hx1 : x ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans_eq (by simp [measureReal_def])
  by_cases hxeq0 : x = 0
  · have hPA : P A = 0 := by
      have hne : P A ≠ ⊤ := measure_ne_top P A
      have h := ofReal_measureReal (μ := P) (s := A)
      rw [show P.real A = 0 from hxeq0, ENNReal.ofReal_zero] at h
      exact h.symm
    rw [Measure.restrict_eq_zero.mpr hPA, lintegral_zero_measure]
    exact bot_le
  · by_cases hxeq1 : x = 1
    · rw [hxeq1, sub_self, lintegral_quantile_Ioo ν ENNReal.measurable_ofReal, ← hmap,
        lintegral_map ENNReal.measurable_ofReal hX]
      exact setLIntegral_le_lintegral A _
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxeq0)
      have hxlt1 : x < 1 := lt_of_le_of_ne hx1 hxeq1
      set c := quantileFunction ν (1 - x)
      have hc0 : 0 ≤ c := quantileFunction_nonneg ν hν (by linarith) (by linarith)
      have hstepA : ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P ≤
          ENNReal.ofReal c * P A + ∫⁻ v, ENNReal.ofReal (max (v - c) 0) ∂ν := by
        calc
          ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P
            ≤ ∫⁻ ω in A, (ENNReal.ofReal c + ENNReal.ofReal (max (X ω - c) 0)) ∂P := by
              refine lintegral_mono fun ω => ?_
              rw [← ENNReal.ofReal_add hc0 (le_max_right _ _)]
              exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (X ω - c) 0])
          _ = (∫⁻ _ in A, ENNReal.ofReal c ∂P) +
              ∫⁻ ω in A, ENNReal.ofReal (max (X ω - c) 0) ∂P :=
              lintegral_add_left measurable_const _
          _ ≤ ENNReal.ofReal c * P A + ∫⁻ ω, ENNReal.ofReal (max (X ω - c) 0) ∂P := by
              rw [setLIntegral_const]
              exact add_le_add_right (setLIntegral_le_lintegral A _) _
          _ = ENNReal.ofReal c * P A + ∫⁻ v, ENNReal.ofReal (max (v - c) 0) ∂ν := by
              congr 1
              rw [← hmap, lintegral_map (by fun_prop) hX]
      have hstepB : ∫⁻ v, ENNReal.ofReal (max (v - c) 0) ∂ν =
          ∫⁻ z in Set.Ioo (1 - x) 1, ENNReal.ofReal (max (quantileFunction ν z - c) 0) := by
        rw [← lintegral_quantile_Ioo ν (by fun_prop)]
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr_ae ?_
        have hnull : ({1 - x} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl, Real.volume_singleton]
        filter_upwards [hnull] with z hz
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
        by_cases h1 : z ∈ Set.Ioo (1 - x) 1
        · have h0 : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h1.1], h1.2⟩
          simp [h0, h1]
        · rw [Set.indicator_of_notMem h1]
          by_cases h0 : z ∈ Set.Ioo (0 : ℝ) 1
          · rw [Set.indicator_of_mem h0]
            have hzlt : z < 1 - x := by
              rcases lt_or_gt_of_ne hz with hlt | hgt
              · exact hlt
              · exfalso; exact h1 ⟨hgt, h0.2⟩
            have hqle : quantileFunction ν z ≤ c :=
              quantileFunction_mono ν hν h0.1 hzlt.le (by linarith)
            have : max (quantileFunction ν z - c) 0 = 0 := max_eq_right (by linarith)
            simp [this]
          · rw [Set.indicator_of_notMem h0]
      have hPA : P A = volume (Set.Ioo (1 - x) 1) := by
        rw [Real.volume_Ioo, show (1 : ℝ) - (1 - x) = x by ring, ofReal_measureReal]
      calc
        ∫⁻ ω in A, ENNReal.ofReal (X ω) ∂P
          ≤ ENNReal.ofReal c * P A + ∫⁻ v, ENNReal.ofReal (max (v - c) 0) ∂ν := hstepA
        _ = (∫⁻ _ in Set.Ioo (1 - x) 1, ENNReal.ofReal c) +
            ∫⁻ z in Set.Ioo (1 - x) 1, ENNReal.ofReal (max (quantileFunction ν z - c) 0) := by
            rw [hPA, ← setLIntegral_const, hstepB]
        _ = ∫⁻ z in Set.Ioo (1 - x) 1,
              (ENNReal.ofReal c + ENNReal.ofReal (max (quantileFunction ν z - c) 0)) := by
            rw [lintegral_add_left measurable_const]
        _ = ∫⁻ z in Set.Ioo (1 - x) 1, ENNReal.ofReal (quantileFunction ν z) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
            have hcle : c ≤ quantileFunction ν z :=
              quantileFunction_mono ν hν (by linarith) hz.1.le hz.2
            rw [← ENNReal.ofReal_add hc0 (le_max_right _ _), max_eq_left (by linarith),
              add_sub_cancel]

private noncomputable def bestOfList {n : ℕ} (k : ℕ)
    (l : List {S : Finset (Fin n) // S.card ≤ k})
    (acc : {S : Finset (Fin n) // S.card ≤ k}) (V : Fin n → ℝ) :
    {S : Finset (Fin n) // S.card ≤ k} :=
  match l with
  | [] => acc
  | a :: tl =>
    bestOfList k tl
      (if (∑ i ∈ acc.1, ENNReal.ofReal (V i)) < (∑ i ∈ a.1, ENNReal.ofReal (V i))
       then a else acc) V

private lemma bestOfList_ge {n : ℕ} (k : ℕ)
    (l : List {S : Finset (Fin n) // S.card ≤ k})
    (acc : {S : Finset (Fin n) // S.card ≤ k}) (V : Fin n → ℝ) :
    (∑ i ∈ acc.1, ENNReal.ofReal (V i)) ≤ ∑ i ∈ (bestOfList k l acc V).1, ENNReal.ofReal (V i) ∧
    ∀ a ∈ l,
      (∑ i ∈ a.1, ENNReal.ofReal (V i)) ≤ ∑ i ∈ (bestOfList k l acc V).1, ENNReal.ofReal (V i) := by
  induction l generalizing acc with
  | nil => simp [bestOfList]
  | cons a tl ih =>
    simp only [bestOfList]
    set acc' := if (∑ i ∈ acc.1, ENNReal.ofReal (V i)) < (∑ i ∈ a.1, ENNReal.ofReal (V i))
      then a else acc
    have hacc : (∑ i ∈ acc.1, ENNReal.ofReal (V i)) ≤ ∑ i ∈ acc'.1, ENNReal.ofReal (V i) := by
      dsimp only [acc']
      split_ifs with h
      · exact h.le
      · exact le_rfl
    have ha : (∑ i ∈ a.1, ENNReal.ofReal (V i)) ≤ ∑ i ∈ acc'.1, ENNReal.ofReal (V i) := by
      dsimp only [acc']
      split_ifs with h
      · exact le_rfl
      · exact le_of_not_gt h
    rcases ih acc' with ⟨h1, h2⟩
    refine ⟨le_trans hacc h1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbtl
    · exact le_trans ha h1
    · exact h2 b hbtl

private lemma measurableSet_bestOfList_eq {n : ℕ} (k : ℕ)
    (l : List {S : Finset (Fin n) // S.card ≤ k})
    (acc : {S : Finset (Fin n) // S.card ≤ k})
    (target : {S : Finset (Fin n) // S.card ≤ k}) :
    MeasurableSet {V : Fin n → ℝ | bestOfList k l acc V = target} := by
  induction l generalizing acc with
  | nil =>
    simp only [bestOfList]
    by_cases h : acc = target
    · simp [h]
    · simp [h]
  | cons a tl ih =>
    simp only [bestOfList]
    have hcond : MeasurableSet {V : Fin n → ℝ |
        (∑ i ∈ acc.1, ENNReal.ofReal (V i)) < (∑ i ∈ a.1, ENNReal.ofReal (V i))} :=
      measurableSet_lt (Finset.measurable_sum _ fun i _ => ENNReal.measurable_ofReal.comp (measurable_pi_apply i))
        (Finset.measurable_sum _ fun i _ => ENNReal.measurable_ofReal.comp (measurable_pi_apply i))
    have hset : {V : Fin n → ℝ | bestOfList k tl
        (if (∑ i ∈ acc.1, ENNReal.ofReal (V i)) < (∑ i ∈ a.1, ENNReal.ofReal (V i))
         then a else acc) V = target} =
        ({V | (∑ i ∈ acc.1, ENNReal.ofReal (V i)) < (∑ i ∈ a.1, ENNReal.ofReal (V i))} ∩
          {V | bestOfList k tl a V = target}) ∪
        ({V | (∑ i ∈ acc.1, ENNReal.ofReal (V i)) < (∑ i ∈ a.1, ENNReal.ofReal (V i))}ᶜ ∩
          {V | bestOfList k tl acc V = target}) := by
      ext V
      by_cases h : (∑ i ∈ acc.1, ENNReal.ofReal (V i)) < (∑ i ∈ a.1, ENNReal.ofReal (V i))
      · simp [h]
      · simp [h]
    rw [hset]
    exact (hcond.inter (ih a)).union (hcond.compl.inter (ih acc))

private lemma U_eq_sum {n : ℕ} (t : ℝ) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    U t μ = ∑ i : Fin n, ∫⁻ v, ENNReal.ofReal (max (v - t) 0) ∂(μ i) := by
  unfold U
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmp := measurePreserving_eval μ i
  rw [← hmp.map_eq, lintegral_map (by fun_prop) (measurable_pi_apply i)]

theorem solution {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, μ i (Set.Iio 0) = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    prophet k μ ≤ lpValue k μ ∧ lpValue k μ ≤ ENNReal.ofReal t * (k : ℝ≥0∞) + U t μ := by
  constructor
  · -- Part 1: prophet k μ ≤ lpValue k μ
    let L : List {S : Finset (Fin n) // S.card ≤ k} := Finset.univ.toList
    let acc₀ : {S : Finset (Fin n) // S.card ≤ k} := ⟨∅, Nat.zero_le k⟩
    let best : (Fin n → ℝ) → {S : Finset (Fin n) // S.card ≤ k} := bestOfList k L acc₀
    let A : Fin n → Set (Fin n → ℝ) := fun i => {V | i ∈ (best V).1}
    have hA_meas : ∀ i : Fin n, MeasurableSet (A i) := by
      intro i
      have hEq : A i = ⋃ S ∈ (Finset.univ.filter fun S : {S : Finset (Fin n) // S.card ≤ k} => i ∈ S.1),
          {V | best V = S} := by
        ext V
        simp [A]
      rw [hEq]
      exact Finset.measurableSet_biUnion _ fun S _ => measurableSet_bestOfList_eq k L acc₀ S
    let x : Fin n → ℝ := fun i => (Measure.pi μ).real (A i)
    have hx_bounds : ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 := fun i =>
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])⟩
    have hx_sum : ∑ i : Fin n, x i ≤ (k : ℝ) := by
      have hENN : ∑ i : Fin n, (Measure.pi μ) (A i) ≤ (k : ℝ≥0∞) := by
        have h1 : ∑ i : Fin n, (Measure.pi μ) (A i) =
            ∫⁻ V, ∑ i : Fin n, Set.indicator (A i) (fun _ => (1 : ℝ≥0∞)) V ∂Measure.pi μ := by
          rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hA_meas i)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_indicator (hA_meas i), setLIntegral_const, one_mul]
        rw [h1]
        calc
          ∫⁻ V, ∑ i : Fin n, Set.indicator (A i) (fun _ => (1 : ℝ≥0∞)) V ∂Measure.pi μ
            ≤ ∫⁻ _V, (k : ℝ≥0∞) ∂Measure.pi μ := by
              refine lintegral_mono fun V => ?_
              have hcard : ∑ i : Fin n, Set.indicator (A i) (fun _ => (1 : ℝ≥0∞)) V =
                  ((best V).1.card : ℝ≥0∞) := by
                simp only [A, Set.indicator, Set.mem_ofPred_eq, ← Finset.sum_filter,
                  Finset.sum_const, nsmul_eq_mul, mul_one]
                congr 2
                ext i
                simp
              rw [hcard]
              exact Nat.cast_le.mpr (best V).2
          _ = (k : ℝ≥0∞) := by simp
      have hsum_real : ∑ i : Fin n, x i = (∑ i : Fin n, (Measure.pi μ) (A i)).toReal := by
        rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
        rfl
      rw [hsum_real]
      exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top k) hENN).trans_eq (ENNReal.toReal_natCast k)
    have hsup_eq : ∀ V : Fin n → ℝ,
        (⨆ S : {S : Finset (Fin n) // S.card ≤ k}, ∑ i ∈ S.1, ENNReal.ofReal (V i)) =
          ∑ i : Fin n, Set.indicator (A i) (fun V => ENNReal.ofReal (V i)) V := by
      intro V
      have h1 : (⨆ S : {S : Finset (Fin n) // S.card ≤ k}, ∑ i ∈ S.1, ENNReal.ofReal (V i)) =
          ∑ i ∈ (best V).1, ENNReal.ofReal (V i) := by
        refine le_antisymm ?_ (le_iSup (fun S : {S : Finset (Fin n) // S.card ≤ k} =>
          ∑ i ∈ S.1, ENNReal.ofReal (V i)) (best V))
        exact iSup_le fun S => (bestOfList_ge k L acc₀ V).2 S (Finset.mem_toList.mpr (Finset.mem_univ S))
      rw [h1]
      simp only [A, Set.indicator, Set.mem_ofPred_eq, ← Finset.sum_filter]
      congr 1
      ext i
      simp
    have hPHT_eq : prophet k μ = ∑ i : Fin n, ∫⁻ V in A i, ENNReal.ofReal (V i) ∂Measure.pi μ := by
      unfold prophet
      simp_rw [hsup_eq]
      rw [lintegral_finsetSum _ fun i _ =>
        (show Measurable (fun V : Fin n → ℝ => ENNReal.ofReal (V i)) by fun_prop).indicator (hA_meas i)]
      refine Finset.sum_congr rfl fun i _ => lintegral_indicator (hA_meas i) _
    rw [hPHT_eq]
    calc
      ∑ i : Fin n, ∫⁻ V in A i, ENNReal.ofReal (V i) ∂Measure.pi μ
        ≤ ∑ i : Fin n, ∫⁻ z in Set.Ioo (1 - x i) 1, ENNReal.ofReal (quantileFunction (μ i) z) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact bathtub_ineq (Measure.pi μ) (μ i) (hμ i) (fun V => V i) (measurable_pi_apply i)
            (measurePreserving_eval μ i).map_eq (A i) (hA_meas i)
      _ ≤ lpValue k μ := by
          unfold lpValue
          exact le_iSup_of_le x (le_iSup_of_le ⟨hx_bounds, hx_sum⟩ le_rfl)
  · -- Part 2: lpValue k μ ≤ ENNReal.ofReal t * k + U t μ
    unfold lpValue
    refine iSup_le fun x => iSup_le fun ⟨hx_bounds, hx_sum⟩ => ?_
    rw [U_eq_sum t μ]
    have hterm : ∀ i : Fin n,
        ∫⁻ z in Set.Ioo (1 - x i) 1, ENNReal.ofReal (quantileFunction (μ i) z) ≤
          ENNReal.ofReal t * ENNReal.ofReal (x i) +
            ∫⁻ v, ENNReal.ofReal (max (v - t) 0) ∂(μ i) := by
      intro i
      have hsub : Set.Ioo (1 - x i) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
        Set.Ioo_subset_Ioo (by linarith [(hx_bounds i).2]) le_rfl
      calc
        ∫⁻ z in Set.Ioo (1 - x i) 1, ENNReal.ofReal (quantileFunction (μ i) z)
          ≤ ∫⁻ z in Set.Ioo (1 - x i) 1,
              (ENNReal.ofReal t + ENNReal.ofReal (max (quantileFunction (μ i) z - t) 0)) := by
            refine lintegral_mono fun z => ?_
            rw [← ENNReal.ofReal_add ht (le_max_right _ _)]
            exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (quantileFunction (μ i) z - t) 0])
        _ = ENNReal.ofReal t * volume (Set.Ioo (1 - x i) 1) +
            ∫⁻ z in Set.Ioo (1 - x i) 1, ENNReal.ofReal (max (quantileFunction (μ i) z - t) 0) := by
            rw [lintegral_add_left measurable_const, setLIntegral_const]
        _ ≤ ENNReal.ofReal t * ENNReal.ofReal (x i) +
            ∫⁻ z in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max (quantileFunction (μ i) z - t) 0) := by
            rw [Real.volume_Ioo, show (1 : ℝ) - (1 - x i) = x i by ring]
            exact add_le_add_right (lintegral_mono_set hsub) _
        _ = ENNReal.ofReal t * ENNReal.ofReal (x i) +
            ∫⁻ v, ENNReal.ofReal (max (v - t) 0) ∂(μ i) := by
            rw [lintegral_quantile_Ioo (μ i) (f := fun v => ENNReal.ofReal (max (v - t) 0)) (by fun_prop)]
    calc
      ∑ i : Fin n, ∫⁻ z in Set.Ioo (1 - x i) 1, ENNReal.ofReal (quantileFunction (μ i) z)
        ≤ ∑ i : Fin n, (ENNReal.ofReal t * ENNReal.ofReal (x i) +
            ∫⁻ v, ENNReal.ofReal (max (v - t) 0) ∂(μ i)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ENNReal.ofReal t * (∑ i : Fin n, ENNReal.ofReal (x i)) +
          ∑ i : Fin n, ∫⁻ v, ENNReal.ofReal (max (v - t) 0) ∂(μ i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ENNReal.ofReal t * ENNReal.ofReal (∑ i : Fin n, x i) +
          ∑ i : Fin n, ∫⁻ v, ENNReal.ofReal (max (v - t) 0) ∂(μ i) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hx_bounds i).1)]
      _ ≤ ENNReal.ofReal t * (k : ℝ≥0∞) +
          ∑ i : Fin n, ∫⁻ v, ENNReal.ofReal (max (v - t) 0) ∂(μ i) := by
          gcongr
          exact (ENNReal.ofReal_le_ofReal hx_sum).trans_eq (ENNReal.ofReal_natCast k)
