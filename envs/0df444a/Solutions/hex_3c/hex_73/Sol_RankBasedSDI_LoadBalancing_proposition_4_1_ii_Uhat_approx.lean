-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.proposition_4_1_ii_Uhat_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:28:59.328151+00:00
-- url     : https://prove2.me/submissions/42c73a9a-2174-45a8-9900-18c880fa5ac9

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_9f.hex_c8.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_Shat_T
import Theorems.hex_6d.hex_6d.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii_Mhat
import Theorems.hex_01.hex_47.Thm_RankBasedSDI_LoadBalancing_xhat_initial_jump
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_uapprox
open RankBasedSDI.LoadBalancing

theorem cadlag_measurable_max (f : ℝ → ℝ) (hf : IsCadlag f) :
    Measurable (fun s => f (max s 0)) := by
  set g : ℕ → ℝ → ℝ := fun n s => ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) with hg
  have hgm : ∀ n, Measurable (fun s => f (g n s)) := by
    intro n
    have : (fun s => f (g n s)) =
        (fun k : ℕ => f (((k : ℝ) + 1) / ((n : ℝ) + 1))) ∘ (fun s : ℝ => ⌊((n : ℝ) + 1) * s⌋₊) :=
      rfl
    rw [this]
    exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
  refine measurable_of_tendsto_metrizable hgm ?_
  rw [tendsto_pi_nhds]
  intro s
  have hc := hf.1 (max s 0) (le_max_right _ _)
  refine hc.tendsto.comp ?_
  have hlow : ∀ n : ℕ, max s 0 < g n s := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [hg]
    rw [lt_div_iff₀ hn]
    rcases le_total 0 s with hs | hs
    · rw [max_eq_left hs]
      have := Nat.lt_floor_add_one (((n : ℝ) + 1) * s)
      linarith
    · rw [max_eq_right hs]
      have : (0 : ℝ) ≤ (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) := Nat.cast_nonneg _
      linarith
  have hup : ∀ n : ℕ, g n s ≤ max s 0 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    show ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) ≤ max s 0 + 1 / ((n : ℝ) + 1)
    rw [div_le_iff₀ hn]
    have key : (max s 0 + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * max s 0 + 1 := by
      field_simp
    rw [key]
    have : (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * max s 0 := by
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left hs]; exact Nat.floor_le (by positivity)
      · rw [max_eq_right hs, Nat.floor_eq_zero.2 (by nlinarith)]; simp
    linarith
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun n => (hlow n).le⟩
  have h2 : Tendsto (fun n : ℕ => max s 0 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (max s 0)) := by
    have := (tendsto_const_nhds (x := max s 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (hlow n).le) hup

theorem meas_rankCount {N : ℕ} (i : Fin N) :
    Measurable (fun x : Fin N → ℝ => rankCount x i) := by
  classical
  unfold rankCount
  simp only [Finset.card_filter]
  refine (Finset.measurable_sum _ fun j _ => ?_).add (Finset.measurable_sum _ fun j _ => ?_)
  · exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const
  · refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hji : j ≤ i
    · simp only [hji, true_and]
      exact measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
    · simp only [hji, false_and, Set.setOf_false, MeasurableSet.empty]

theorem meas_rank {N : ℕ} (i : Fin N) : Measurable (fun x : Fin N → ℝ => rank x i) := by
  refine measurable_to_countable' fun k => ?_
  have : (fun x : Fin N → ℝ => rank x i) ⁻¹' {k} =
      (fun x : Fin N → ℝ => rankCount x i - 1) ⁻¹' {k.val} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rfl
  rw [this]
  exact ((meas_rankCount i).sub_const 1) (measurableSet_singleton _)

theorem p_le_one {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (r : Fin N) : S.p r ≤ 1 := by
  rw [← S.p_sum]
  exact Finset.single_le_sum (f := S.p) (fun j _ => S.p_nonneg j) (Finset.mem_univ r)

theorem phatSharp_lip {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (i : Fin N) (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    |PhatSharp H n ω u i - PhatSharp H n ω s i| ≤ H.lam0 * |u - s| := by
  set q : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω x) i) with hq
  set q' : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω (max x 0)) i) with hq'
  have hq'm : Measurable q' := by
    have h1 : Measurable (fun x : ℝ => fun j => S.X n j ω (max x 0)) :=
      measurable_pi_lambda _ fun j => cadlag_measurable_max _ (S.X_cadlag n j ω)
    exact (measurable_of_countable S.p).comp ((meas_rank i).comp h1)
  have hII : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable q volume a b := by
    intro a b ha hb
    have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun x hx =>
      Set.mem_Ici.2 (le_trans (le_min ha hb) hx.1)
    have h1 : IntegrableOn q' (Set.uIcc a b) := by
      refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
        hq'm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
      exact p_le_one S _
    have h2 : IntegrableOn q (Set.uIcc a b) := by
      refine h1.congr_fun (fun x hx => ?_) measurableSet_uIcc
      simp only [hq, hq', max_eq_left (Set.mem_Ici.1 (hsub hx))]
    exact h2.intervalIntegrable
  have e : PhatSharp H n ω u i - PhatSharp H n ω s i = H.lam0 * ∫ x in s..u, q x := by
    simp only [PhatSharp]
    rw [← mul_sub]
    congr 1
    exact intervalIntegral.integral_interval_sub_left (hII 0 u le_rfl hu) (hII 0 s le_rfl hs)
  rw [e, abs_mul, abs_of_pos H.lam0_pos]
  refine mul_le_mul_of_nonneg_left ?_ H.lam0_pos.le
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := u) (C := 1)
    (f := q) (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
      exact p_le_one S _)
  rw [Real.norm_eq_abs, one_mul] at this
  exact this

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem supDist_add_le (F G : ℝ → Fin N → ℝ) (t : ℝ) :
    supDist (fun s i => F s i + G s i) (fun _ _ => 0) t ≤
      supDist F (fun _ _ => 0) t + supDist G (fun _ _ => 0) t := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  calc ENNReal.ofReal (∑ i, |F s i + G s i - 0|)
      ≤ ENNReal.ofReal (∑ i, |F s i - 0| + ∑ i, |G s i - 0|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by simpa using abs_add_le (F s i) (G s i)
    _ = ENNReal.ofReal (∑ i, |F s i - 0|) + ENNReal.ofReal (∑ i, |G s i - 0|) :=
        ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ _ := add_le_add
        (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
          ENNReal.ofReal (∑ i, |F r i - 0|)) s hs le_rfl)
        (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
          ENNReal.ofReal (∑ i, |G r i - 0|)) s hs le_rfl)

theorem uoc_add (P : Measure Ω) (F G : ℕ → Ω → ℝ → Fin N → ℝ)
    (hF : UocInProb P F (fun _ _ => 0)) (hG : UocInProb P G (fun _ _ => 0)) :
    UocInProb P (fun n ω t i => F n ω t i + G n ω t i) (fun _ _ => 0) := by
  intro t ht ε hε
  have h := (hF t ht (ε / 2) (by positivity)).add (hG t ht (ε / 2) (by positivity))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have h1 := supDist_add_le (F n ω) (G n ω) t
  have h2 : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have := ENNReal.add_lt_add hcon.1 hcon.2
  rw [← h2] at this
  exact absurd (hω.trans h1) (not_le.2 this)

theorem uoc_neg (P : Measure Ω) (F : ℕ → Ω → ℝ → Fin N → ℝ)
    (hF : UocInProb P F (fun _ _ => 0)) :
    UocInProb P (fun n ω t i => - F n ω t i) (fun _ _ => 0) := by
  intro t ht ε hε
  have e : ∀ n ω, supDist (fun t i => - F n ω t i) (fun _ _ => 0) t =
      supDist (F n ω) (fun _ _ => 0) t := by
    intro n ω; unfold supDist; simp only [sub_zero, abs_neg]
  simp_rw [e]
  exact hF t ht ε hε

theorem uoc_of_bound (P : Measure Ω) (F : ℕ → Ω → ℝ → Fin N → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 t, ∑ i, |F n ω s i| ≤ b n) :
    UocInProb P F (fun _ _ => 0) := by
  intro t ht ε hε
  obtain ⟨b, hb, hbd⟩ := h t ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_order.1 hb).2 ε hε] with n hn
  symm
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hbd n))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hall
  refine absurd hω (not_le.2 (lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hε).2 hn)))
  unfold supDist
  refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
  simpa using hall s hs

end Aux_RankBasedSDI_uapprox

open Aux_RankBasedSDI_uapprox RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) :
    UocInProb S.P (fun n ω t i => Uhat H n ω t i - (Xhat S n ω 0 i + Ehat S n ω t i -
      Shat S n ω t i + driftM H i * t + PhatSharp H n ω t i)) (fun _ _ => 0) := by
  have hsum : (fun n ω t i => Uhat H n ω t i - (Xhat S n ω 0 i + Ehat S n ω t i -
      Shat S n ω t i + driftM H i * t + PhatSharp H n ω t i)) =
      fun n ω t i => ((((Xhat0 S n ω i - Xhat S n ω 0 i) + Mhat S n ω t i) +
        (Phat S n ω t i - PhatSharp H n ω t i)) +
        -(Shat S n ω (S.T n i ω t) i - Shat S n ω t i)) + (mhatN H n i - driftM H i) * t := by
    funext n ω t i
    simp only [Uhat, Mhat]
    ring
  rw [hsum]
  have hsq : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine uoc_add _ _ _ (uoc_add _ _ _ (uoc_add _ _ _ (uoc_add _ _ _ ?_ ?_) ?_) ?_) ?_
  · -- initial jump
    refine uoc_of_bound _ _ fun t _ => ⟨fun n => N * (Real.sqrt n)⁻¹, (by simpa using hsq.const_mul (N : ℝ)),
      fun n => ?_⟩
    filter_upwards [xhat_initial_jump S n] with ω hω s _
    calc ∑ i, |Xhat0 S n ω i - Xhat S n ω 0 i| ≤ ∑ _i : Fin N, (Real.sqrt n)⁻¹ :=
          Finset.sum_le_sum fun i _ => by rw [abs_sub_comm]; exact hω i
      _ = N * (Real.sqrt n)⁻¹ := by simp
  · exact lemma_4_4_iii_Mhat S H
  · -- `P̂ⁿ − P̂^{#,n}`
    refine uoc_of_bound _ _ fun t ht => ⟨fun n => N * (|(S.lam0 n : ℝ) / Real.sqrt n - H.lam0| * t),
      ?_, fun n => Eventually.of_forall fun ω s hs => ?_⟩
    · have := ((H.tendsto_lam0Hat.sub_const H.lam0).abs.mul_const t).const_mul (N : ℝ)
      simpa using this
    · have hint : ∀ i, |∫ x in (0 : ℝ)..s, S.p (rank (fun j => S.X n j ω x) i)| ≤ s := by
        intro i
        have h := phatSharp_lip H n ω i 0 s le_rfl hs.1
        simp only [PhatSharp, intervalIntegral.integral_same, mul_zero, sub_zero, abs_mul,
          abs_of_pos H.lam0_pos] at h
        rw [abs_of_nonneg hs.1] at h
        exact le_of_mul_le_mul_left h H.lam0_pos
      calc ∑ i, |Phat S n ω s i - PhatSharp H n ω s i|
          ≤ ∑ _i : Fin N, |(S.lam0 n : ℝ) / Real.sqrt n - H.lam0| * t := by
            refine Finset.sum_le_sum fun i _ => ?_
            simp only [Phat, PhatSharp]
            rw [← sub_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left ((hint i).trans hs.2) (abs_nonneg _)
        _ = N * (|(S.lam0 n : ℝ) / Real.sqrt n - H.lam0| * t) := by simp
  · exact uoc_neg _ _ (proposition_4_1_ii_Shat_T S H μ₀ hIC)
  · -- `(m̂ⁿ − m) t`
    refine uoc_of_bound _ _ fun t ht => ⟨fun n => t * ∑ i, |mhatN H n i - driftM H i|, ?_,
      fun n => Eventually.of_forall fun ω s hs => ?_⟩
    · have h1 : ∀ i, Tendsto (fun n => |mhatN H n i - driftM H i|) atTop (𝓝 0) := by
        intro i
        have := ((H.tendsto_lamHat i).sub (H.tendsto_muHat i)).sub_const (driftM H i)
        simpa [mhatN, driftM] using this.abs
      have := (tendsto_finsetSum Finset.univ fun i _ => h1 i).const_mul t
      simpa using this
    · show _ ≤ t * ∑ i, |mhatN H n i - driftM H i|
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg hs.1, mul_comm]
      exact mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
