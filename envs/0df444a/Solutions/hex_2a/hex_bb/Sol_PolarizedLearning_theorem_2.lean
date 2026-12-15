-- Prove2me | solution 1 for PolarizedLearning.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:50:45.436379+00:00
-- url     : https://prove2.me/submissions/7fe893a1-9fe9-4ee7-81ba-6853411e8922

import Mathlib
import Definitions.hex_c0.hex_7a.Def_PolarizedLearning_Model

open MeasureTheory Filter Topology

theorem telesc (y : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    y b - y a = ∑ i ∈ Finset.Ico a b, (y (i+1) - y i) := by
  rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_range_sub, Finset.sum_range_sub]; ring

theorem no_down_crossing (y d e : ℕ → ℝ) (lo hi : ℝ) (hlh : lo < hi)
    (hrec : ∀ i, y (i+1) - y i = d i + e i)
    (hd : ∃ N0, ∀ i ≥ N0, lo ≤ y i → y i ≤ hi → 0 ≤ d i)
    (hstep : Tendsto (fun i => y (i+1) - y i) atTop (𝓝 0))
    (hC : CauchySeq (fun m => ∑ i ∈ Finset.range m, e i)) :
    ¬ ((∃ᶠ i in atTop, hi < y i) ∧ (∃ᶠ i in atTop, y i < lo)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨N0, hN0⟩ := hd
  have hε : 0 < (hi - lo) / 3 := by linarith
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 hstep) ((hi - lo) / 3) hε
  obtain ⟨N2, hN2⟩ := (Metric.cauchySeq_iff.1 hC) ((hi - lo) / 3) hε
  set N := max N0 (max N1 N2) with hN
  obtain ⟨n1, hn1N, hn1⟩ := Filter.frequently_atTop.1 h1 N
  have hex : ∃ m, n1 < m ∧ y m < lo := by
    obtain ⟨m, hm, hm2⟩ := Filter.frequently_atTop.1 h2 (n1 + 1)
    exact ⟨m, by omega, hm2⟩
  classical
  set T1 := Nat.find hex with hT1
  have hT1spec : n1 < T1 ∧ y T1 < lo := Nat.find_spec hex
  have hT1min : ∀ i, i < T1 → ¬ (n1 < i ∧ y i < lo) := fun i hi => Nat.find_min hex hi
  set T0 := Nat.findGreatest (fun j => hi < y j) (T1 - 1) with hT0
  have hT0P : hi < y T0 :=
    Nat.findGreatest_spec (P := fun j => hi < y j) (m := n1) (by omega) hn1
  have hT0ge : n1 ≤ T0 := Nat.le_findGreatest (by omega) hn1
  have hT0le : T0 ≤ T1 - 1 := Nat.findGreatest_le _
  have hT0gr : ∀ k, T0 < k → k ≤ T1 - 1 → ¬ (hi < y k) := fun k hk hk2 =>
    Nat.findGreatest_is_greatest hk hk2
  have hsum : y T1 - y (T0+1) = ∑ i ∈ Finset.Ico (T0+1) T1, (d i + e i) := by
    rw [telesc y (T0+1) T1 (by omega)]
    exact Finset.sum_congr rfl (fun i _ => hrec i)
  have hdnn : 0 ≤ ∑ i ∈ Finset.Ico (T0+1) T1, d i := by
    apply Finset.sum_nonneg
    intro i hi'
    rw [Finset.mem_Ico] at hi'
    apply hN0 i (by omega)
    · by_contra hcon
      exact hT1min i (by omega) ⟨by omega, not_le.1 hcon⟩
    · exact not_lt.1 (hT0gr i (by omega) (by omega))
  have hesum : ∑ i ∈ Finset.Ico (T0+1) T1, e i = (∑ i ∈ Finset.range T1, e i) - ∑ i ∈ Finset.range (T0+1), e i :=
    Finset.sum_Ico_eq_sub _ (by omega)
  have hdist := hN2 T1 (by omega) (T0+1) (by omega)
  rw [Real.dist_eq, abs_lt] at hdist
  have hst := hN1 T0 (by omega)
  rw [Real.dist_eq, sub_zero, abs_lt] at hst
  rw [Finset.sum_add_distrib] at hsum
  linarith [hdist.1, hdist.2, hst.1, hst.2, hT1spec.2]

theorem no_up_crossing (y d e : ℕ → ℝ) (lo hi : ℝ) (hlh : lo < hi)
    (hrec : ∀ i, y (i+1) - y i = d i + e i)
    (hd : ∃ N0, ∀ i ≥ N0, lo ≤ y i → y i ≤ hi → d i ≤ 0)
    (hstep : Tendsto (fun i => y (i+1) - y i) atTop (𝓝 0))
    (hC : CauchySeq (fun m => ∑ i ∈ Finset.range m, e i)) :
    ¬ ((∃ᶠ i in atTop, hi < y i) ∧ (∃ᶠ i in atTop, y i < lo)) := by
  have hC' : CauchySeq (fun m => ∑ i ∈ Finset.range m, (- e i)) := by
    have := hC.neg
    convert this using 1
    funext m; simp [Finset.sum_neg_distrib]
  have hs' : Tendsto (fun i => (-y (i+1)) - (-y i)) atTop (𝓝 0) := by
    have := hstep.neg
    simp only [neg_zero] at this
    convert this using 1
    funext i; ring
  have := no_down_crossing (fun i => - y i) (fun i => - d i) (fun i => - e i) (-hi) (-lo)
    (by linarith) (fun i => by linarith [hrec i])
    (by obtain ⟨N0, h⟩ := hd; exact ⟨N0, fun i hi1 h1 h2 => by linarith [h i hi1 (by linarith) (by linarith)]⟩)
    hs' hC'
  rintro ⟨h1, h2⟩
  apply this
  refine ⟨?_, ?_⟩
  · exact h2.mono (fun i hi => by linarith)
  · exact h1.mono (fun i hi => by linarith)

theorem drift_pos (y d e : ℕ → ℝ) (η : ℝ) (hη : 0 < η)
    (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    (hrec : ∀ i, y (i+1) - y i = d i + e i)
    (hd : ∃ N : ℕ, ∀ i : ℕ, i ≥ N → η / ((i:ℝ) + 1) ≤ d i)
    (hC : CauchySeq (fun m => ∑ i ∈ Finset.range m, e i)) : False := by
  obtain ⟨N, hN⟩ := hd
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨R, hR⟩ : ∃ R, ∀ m, |∑ i ∈ Finset.range m, e i| ≤ R := by
    obtain ⟨R, hR⟩ := hL.bddAbove_range
    obtain ⟨R', hR'⟩ := hL.bddBelow_range
    refine ⟨max R (-R'), fun m => ?_⟩
    rw [abs_le]
    constructor
    · have := hR' ⟨m, rfl⟩
      have := le_max_right R (-R'); linarith
    · have := hR ⟨m, rfl⟩
      have := le_max_left R (-R'); linarith
  have hharm := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hev := (hharm.eventually_gt_atTop ((1 + 2 * R) / η + ∑ i ∈ Finset.range N, 1 / ((i:ℝ) + 1)))
  obtain ⟨m, hm1, hm2⟩ := (hev.and (eventually_ge_atTop N)).exists
  have hsum : y m - y N = ∑ i ∈ Finset.Ico N m, (d i + e i) := by
    rw [telesc y N m hm2]
    exact Finset.sum_congr rfl (fun i _ => hrec i)
  rw [Finset.sum_add_distrib] at hsum
  have h1 : ∑ i ∈ Finset.Ico N m, η / ((i:ℝ) + 1) ≤ ∑ i ∈ Finset.Ico N m, d i :=
    Finset.sum_le_sum (fun i hi => hN i (Finset.mem_Ico.1 hi).1)
  have h2 : ∑ i ∈ Finset.Ico N m, η / ((i:ℝ) + 1) =
      η * ((∑ i ∈ Finset.range m, 1 / ((i:ℝ) + 1)) - ∑ i ∈ Finset.range N, 1 / ((i:ℝ) + 1)) := by
    rw [← Finset.sum_Ico_eq_sub _ hm2, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h3 : ∑ i ∈ Finset.Ico N m, e i = (∑ i ∈ Finset.range m, e i) - ∑ i ∈ Finset.range N, e i :=
    Finset.sum_Ico_eq_sub _ hm2
  have hRm := abs_le.1 (hR m)
  have hRN := abs_le.1 (hR N)
  have hy1 := hy m
  have hy2 := hy N
  have h4 : (1 + 2 * R) / η < (∑ i ∈ Finset.range m, 1 / ((i:ℝ) + 1)) - ∑ i ∈ Finset.range N, 1 / ((i:ℝ) + 1) := by
    linarith
  have h5 : 1 + 2 * R < η * ((∑ i ∈ Finset.range m, 1 / ((i:ℝ) + 1)) - ∑ i ∈ Finset.range N, 1 / ((i:ℝ) + 1)) := by
    have := mul_lt_mul_of_pos_left h4 hη
    rwa [mul_div_cancel₀ _ hη.ne'] at this
  rw [h3] at hsum
  rw [h2] at h1
  linarith [hy1.1, hy1.2, hy2.1, hy2.2]

theorem drift_neg (y d e : ℕ → ℝ) (η : ℝ) (hη : 0 < η)
    (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    (hrec : ∀ i, y (i+1) - y i = d i + e i)
    (hd : ∃ N : ℕ, ∀ i : ℕ, i ≥ N → d i ≤ -(η / ((i:ℝ) + 1)))
    (hC : CauchySeq (fun m => ∑ i ∈ Finset.range m, e i)) : False := by
  have hC' : CauchySeq (fun m => ∑ i ∈ Finset.range m, (- e i)) := by
    have := hC.neg
    convert this using 1
    funext m; simp [Finset.sum_neg_distrib]
  refine drift_pos (fun i => 1 - y i) (fun i => - d i) (fun i => - e i) η hη
    (fun i => ⟨by linarith [(hy i).2], by linarith [(hy i).1]⟩)
    (fun i => by linarith [hrec i]) ?_ hC'
  obtain ⟨N, hN⟩ := hd
  exact ⟨N, fun i hi => by linarith [hN i hi]⟩

theorem sign_interval (h : ℝ → ℝ) (hc : ContinuousOn h (Set.Icc 0 1)) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c d, a < c ∧ c < d ∧ d < b ∧
      ((∀ x ∈ Set.Icc c d, 0 ≤ h x) ∨ (∀ x ∈ Set.Icc c d, h x ≤ 0)) := by
  by_cases hz : ∀ w ∈ Set.Ioo a b, h w = 0
  · refine ⟨a + (b - a) / 3, a + 2 * (b - a) / 3, by linarith, by linarith, by linarith, Or.inl ?_⟩
    intro x hx
    rw [hz x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  · push Not at hz
    obtain ⟨w, hw, hhw⟩ := hz
    have hcw : ContinuousAt h w := by
      apply hc.continuousAt
      exact Icc_mem_nhds (by linarith [hw.1]) (by linarith [hw.2])
    have hpos : 0 < min (w - a) (b - w) := lt_min (by linarith [hw.1]) (by linarith [hw.2])
    rcases lt_or_gt_of_ne hhw with hneg | hpos'
    · have hev := hcw.eventually (gt_mem_nhds hneg)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      set δ' := min δ (min (w - a) (b - w)) / 2 with hδ'
      have hδ'pos : 0 < δ' := by positivity
      have h1 : δ' < δ := by
        have := min_le_left δ (min (w - a) (b - w)); simp only [hδ']; linarith [lt_min hδ hpos]
      have h2 : δ' < w - a := by
        have := (min_le_right δ (min (w - a) (b - w))).trans (min_le_left _ _)
        simp only [hδ']; linarith [lt_min hδ hpos]
      have h3 : δ' < b - w := by
        have := (min_le_right δ (min (w - a) (b - w))).trans (min_le_right _ _)
        simp only [hδ']; linarith [lt_min hδ hpos]
      refine ⟨w - δ', w + δ', by linarith, by linarith, by linarith, Or.inr ?_⟩
      intro x hx
      have : dist x w < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
      exact (hball this).le
    · have hev := hcw.eventually (lt_mem_nhds hpos')
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      set δ' := min δ (min (w - a) (b - w)) / 2 with hδ'
      have hδ'pos : 0 < δ' := by positivity
      have h1 : δ' < δ := by
        have := min_le_left δ (min (w - a) (b - w)); simp only [hδ']; linarith [lt_min hδ hpos]
      have h2 : δ' < w - a := by
        have := (min_le_right δ (min (w - a) (b - w))).trans (min_le_left _ _)
        simp only [hδ']; linarith [lt_min hδ hpos]
      have h3 : δ' < b - w := by
        have := (min_le_right δ (min (w - a) (b - w))).trans (min_le_right _ _)
        simp only [hδ']; linarith [lt_min hδ hpos]
      refine ⟨w - δ', w + δ', by linarith, by linarith, by linarith, Or.inl ?_⟩
      intro x hx
      have : dist x w < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
      exact (hball this).le

theorem det_conv (y : ℕ → ℝ) (k : ℝ → ℝ) (hk : ContinuousOn k (Set.Icc 0 1)) (e : ℕ → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    (hrec : ∀ i, 2 ≤ i → y (i+1) - y i = (k (y i) - y i) / ((i:ℝ) + 1) + e i)
    (hstep : Tendsto (fun i => y (i+1) - y i) atTop (𝓝 0))
    (hC : CauchySeq (fun m => ∑ i ∈ Finset.range m, e i)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, k x = x ∧ Tendsto y atTop (𝓝 x) := by
  set d : ℕ → ℝ := fun i => (k (y i) - y i) / ((i:ℝ) + 1) with hd
  set e' : ℕ → ℝ := fun i => y (i+1) - y i - d i with he'
  have hrec' : ∀ i, y (i+1) - y i = d i + e' i := fun i => by simp only [he']; ring
  have hee : ∀ i, 2 ≤ i → e' i = e i := fun i hi => by simp only [he']; rw [hrec i hi]; ring
  have hC' : CauchySeq (fun m => ∑ i ∈ Finset.range m, e' i) := by
    have hcst : ∀ m, 2 ≤ m → ∑ i ∈ Finset.range m, (e' i - e i) = ∑ i ∈ Finset.range 2, (e' i - e i) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ n hn ih => rw [Finset.sum_range_succ, ih, hee n hn]; ring
    have hconst : CauchySeq (fun m => ∑ i ∈ Finset.range m, (e' i - e i)) := by
      apply Filter.Tendsto.cauchySeq (x := ∑ i ∈ Finset.range 2, (e' i - e i))
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 2] with m hm
      exact (hcst m hm).symm
    have := hC.add hconst
    convert this using 1
    funext m; simp [Finset.sum_sub_distrib]
  have hbd' : IsBoundedUnder (· ≤ ·) atTop y :=
    ⟨1, by simp only [eventually_map]; exact Eventually.of_forall (fun i => (hy i).2)⟩
  have hbd2 : IsBoundedUnder (· ≥ ·) atTop y :=
    ⟨0, by simp only [eventually_map]; exact Eventually.of_forall (fun i => (hy i).1)⟩
  have hcob1 : IsCoboundedUnder (· ≥ ·) atTop y := hbd'.isCoboundedUnder_flip
  have hcob2 : IsCoboundedUnder (· ≤ ·) atTop y := hbd2.isCoboundedUnder_flip
  have hle : liminf y atTop ≤ limsup y atTop := liminf_le_limsup hbd' hbd2
  have hconv : liminf y atTop = limsup y atTop := by
    by_contra hne
    have hlt : liminf y atTop < limsup y atTop := lt_of_le_of_ne hle hne
    obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    obtain ⟨b, hb1, hb2⟩ := exists_between ha2
    have f1 : ∃ᶠ i in atTop, y i < a := frequently_lt_of_liminf_lt hcob1 ha1
    have f2 : ∃ᶠ i in atTop, b < y i := frequently_lt_of_lt_limsup hcob2 hb2
    have hl0 : 0 ≤ liminf y atTop := le_liminf_of_le hcob1 (Eventually.of_forall (fun i => (hy i).1))
    have hl1 : limsup y atTop ≤ 1 := limsup_le_of_le hcob2 (Eventually.of_forall (fun i => (hy i).2))
    obtain ⟨c, c', hac, hcc, hcb, hsgn⟩ := sign_interval (fun x => k x - x)
      (hk.sub continuousOn_id) a b (by linarith) (by linarith) (by linarith)
    have g1 : ∃ᶠ i in atTop, c' < y i := f2.mono (fun i hi => by linarith)
    have g2 : ∃ᶠ i in atTop, y i < c := f1.mono (fun i hi => by linarith)
    rcases hsgn with hs | hs
    · exact no_down_crossing y d e' c c' hcc hrec'
        ⟨0, fun i _ h1 h2 => div_nonneg (hs (y i) ⟨h1, h2⟩) (by positivity)⟩ hstep hC' ⟨g1, g2⟩
    · exact no_up_crossing y d e' c c' hcc hrec'
        ⟨0, fun i _ h1 h2 => div_nonpos_of_nonpos_of_nonneg (hs (y i) ⟨h1, h2⟩) (by positivity)⟩
        hstep hC' ⟨g1, g2⟩
  have hty : Tendsto y atTop (𝓝 (liminf y atTop)) :=
    tendsto_of_liminf_eq_limsup rfl hconv.symm hbd' hbd2
  have hl0 : 0 ≤ liminf y atTop := le_liminf_of_le hcob1 (Eventually.of_forall (fun i => (hy i).1))
  have hl1 : limsup y atTop ≤ 1 := limsup_le_of_le hcob2 (Eventually.of_forall (fun i => (hy i).2))
  have hxm : liminf y atTop ∈ Set.Icc (0:ℝ) 1 := ⟨hl0, by linarith⟩
  set x := liminf y atTop with hx
  refine ⟨x, hxm, ?_, hty⟩
  have hcont : ContinuousWithinAt (fun x => k x - x) (Set.Icc 0 1) x :=
    (hk.sub continuousOn_id) x hxm
  have hty' : Tendsto y atTop (𝓝[Set.Icc 0 1] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hty, Eventually.of_forall hy⟩
  rcases lt_trichotomy (k x - x) 0 with hneg | hzero | hpos
  · exfalso
    have hev := hcont.eventually (gt_mem_nhds (show k x - x < (k x - x) / 2 by linarith))
    have hev2 := hty'.eventually hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev2
    refine drift_neg y d e' (-(k x - x) / 2) (by linarith) hy hrec' ⟨N, fun i hi => ?_⟩ hC'
    have h1 : k (y i) - y i ≤ -(-(k x - x) / 2) := by
      have := hN i hi; linarith
    calc d i ≤ (-(-(k x - x) / 2)) / ((i:ℝ) + 1) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = -((-(k x - x) / 2) / ((i:ℝ) + 1)) := neg_div _ _
  · linarith
  · exfalso
    have hev := hcont.eventually (lt_mem_nhds (show (k x - x) / 2 < k x - x by linarith))
    have hev2 := hty'.eventually hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev2
    refine drift_pos y d e' ((k x - x) / 2) (by linarith) hy hrec' ⟨N, fun i hi => ?_⟩ hC'
    have := hN i hi
    simp only [hd]
    exact div_le_div_of_nonneg_right this.le (by positivity)

theorem mart_conv {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Filtration ℕ mΩ) (η : ℕ → Ω → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hmeas : ∀ j, StronglyMeasurable[G (j+1)] (η j))
    (hbd : ∀ j ω, |η j ω| ≤ B)
    (hmd : ∀ j, μ[η j | G j] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun m => ∑ j ∈ Finset.range m, η j ω / ((j:ℝ) + 3)) atTop (𝓝 L) := by
  set M : ℕ → Ω → ℝ := fun m ω => ∑ j ∈ Finset.range m, η j ω / ((j:ℝ) + 3) with hM
  have hint_of : ∀ f : Ω → ℝ, StronglyMeasurable f → ∀ C : ℝ, (∀ ω, |f ω| ≤ C) → Integrable f μ :=
    fun f hf C hC => Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hC ω))
  have hηm : ∀ j, StronglyMeasurable (η j) := fun j => (hmeas j).mono (G.le _)
  have hηint : ∀ j, Integrable (η j) μ := fun j => hint_of _ (hηm j) B (hbd j)
  have hMmeas : ∀ m, StronglyMeasurable[G m] (M m) := by
    intro m
    have hrw : M m = ∑ j ∈ Finset.range m, fun ω => η j ω / ((j:ℝ) + 3) := by
      funext ω; simp [hM, Finset.sum_apply]
    rw [hrw]
    refine Finset.stronglyMeasurable_sum (m := G m) _ ?_
    intro j hj
    have := Finset.mem_range.1 hj
    have h := StronglyMeasurable.const_mul (mα := G m) ((hmeas j).mono (G.mono (by omega : j + 1 ≤ m))) (((j:ℝ)+3)⁻¹)
    convert h using 1
    funext ω; simp [div_eq_inv_mul]
  have hMm : ∀ m, StronglyMeasurable (M m) := fun m => (hMmeas m).mono (G.le m)
  have hMb : ∀ m ω, |M m ω| ≤ (m:ℝ) * B := by
    intro m ω
    simp only [hM]
    calc |∑ j ∈ Finset.range m, η j ω / ((j:ℝ) + 3)|
        ≤ ∑ j ∈ Finset.range m, |η j ω / ((j:ℝ) + 3)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, B := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (j:ℝ) + 3)]
          calc |η j ω| / ((j:ℝ) + 3) ≤ |η j ω| := div_le_self (abs_nonneg _) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
            _ ≤ B := hbd j ω
      _ = (m:ℝ) * B := by simp
  have hMint : ∀ m, Integrable (M m) μ := fun m => hint_of _ (hMm m) _ (hMb m)
  have hmart : Martingale M G μ := by
    apply martingale_nat
    · exact fun m => hMmeas m
    · exact hMint
    · intro i
      have hsucc : M (i+1) = M i + (((i:ℝ)+3)⁻¹ • η i) := by
        funext ω; simp [hM, Finset.sum_range_succ, div_eq_inv_mul]
      rw [hsucc]
      have h1 := condExp_add (m := G i) (hMint i) ((hηint i).smul (((i:ℝ)+3)⁻¹))
      have h2 : μ[M i | G i] = M i := condExp_of_stronglyMeasurable (G.le i) (hMmeas i) (hMint i)
      have h3 := condExp_smul (m := G i) (μ := μ) (((i:ℝ)+3)⁻¹) (η i)
      filter_upwards [h1, h3, hmd i] with ω a b c
      rw [a, Pi.add_apply, h2, b]
      simp [c]
  have hcross : ∀ m, ∫ ω, M m ω * η m ω ∂μ = 0 := by
    intro m
    have hprod : Integrable (fun ω => M m ω * η m ω) μ :=
      hint_of _ ((hMm m).mul (hηm m)) (((m:ℝ) * B) * B) (fun ω => by
        rw [abs_mul]; exact mul_le_mul (hMb m ω) (hbd m ω) (abs_nonneg _) (by positivity))
    have := condExp_mul_of_stronglyMeasurable_left (m := G m) (μ := μ) (hMmeas m)
      (by exact hprod) (hηint m)
    rw [← integral_condExp (G.le m) (f := fun ω => M m ω * η m ω)]
    have h0 : (μ[fun ω => M m ω * η m ω | G m]) =ᵐ[μ] 0 := by
      filter_upwards [this, hmd m] with ω a b
      refine a.trans ?_
      rw [Pi.mul_apply, b]; simp
    rw [integral_congr_ae h0]; simp
  have hsq : ∀ m, ∫ ω, (M m ω)^2 ∂μ ≤ B^2 * (1/2 - 1/((m:ℝ)+2)) := by
    intro m
    induction m with
    | zero => simp [hM]
    | succ m ih =>
      have hc : (0:ℝ) < ((m:ℝ)+3)⁻¹ := by positivity
      set c : ℝ := ((m:ℝ)+3)⁻¹ with hcdef
      have hsucc : ∀ ω, (M (m+1) ω)^2 = (M m ω)^2 + (2*c) * (M m ω * η m ω) + c^2 * (η m ω)^2 := by
        intro ω
        simp only [hM, Finset.sum_range_succ, hcdef, div_eq_inv_mul]
        ring
      have i1 : Integrable (fun ω => (M m ω)^2) μ :=
        hint_of _ ((hMm m).pow 2) (((m:ℝ) * B)^2) (fun ω => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMb m ω) 2)
      have i2 : Integrable (fun ω => M m ω * η m ω) μ :=
        hint_of _ ((hMm m).mul (hηm m)) (((m:ℝ) * B) * B) (fun ω => by
          rw [abs_mul]; exact mul_le_mul (hMb m ω) (hbd m ω) (abs_nonneg _) (by positivity))
      have i3 : Integrable (fun ω => (η m ω)^2) μ :=
        hint_of _ ((hηm m).pow 2) (B^2) (fun ω => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd m ω) 2)
      have e1 : ∫ ω, (M (m+1) ω)^2 ∂μ = ∫ ω, (M m ω)^2 ∂μ + (2*c) * ∫ ω, M m ω * η m ω ∂μ
          + c^2 * ∫ ω, (η m ω)^2 ∂μ := by
        simp_rw [hsucc]
        have j1 : Integrable (fun ω => M m ω ^ 2 + 2*c*(M m ω * η m ω)) μ := i1.add (i2.const_mul _)
        rw [integral_add j1 (i3.const_mul _), integral_add i1 (i2.const_mul _),
          integral_const_mul, integral_const_mul]
      have e2 : ∫ ω, (η m ω)^2 ∂μ ≤ B^2 := by
        calc ∫ ω, (η m ω)^2 ∂μ ≤ ∫ ω, B^2 ∂μ :=
              integral_mono i3 (integrable_const _) (fun ω => by
                have := hbd m ω
                have h0 := abs_nonneg (η m ω)
                nlinarith [sq_abs (η m ω)])
          _ = B^2 := by simp
      rw [e1, hcross m, mul_zero, add_zero]
      have h4 : c^2 ≤ 1/((m:ℝ)+2) - 1/((m:ℝ)+3) := by
        rw [hcdef, inv_pow, div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h5 : c^2 * ∫ ω, (η m ω)^2 ∂μ ≤ c^2 * B^2 := mul_le_mul_of_nonneg_left e2 (sq_nonneg c)
      push_cast
      have h7 : ((m:ℝ) + 1 + 2) = (m:ℝ) + 3 := by ring
      rw [h7]
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg B)]
  have hL1 : ∀ m, eLpNorm (M m) 1 μ ≤ ((1 + B^2).toNNReal : NNReal) := by
    intro m
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hMint m)]
    have : ∫ ω, ‖M m ω‖ ∂μ ≤ 1 + B^2 := by
      have i1 : Integrable (fun ω => (M m ω)^2) μ :=
        hint_of _ ((hMm m).pow 2) (((m:ℝ) * B)^2) (fun ω => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMb m ω) 2)
      calc ∫ ω, ‖M m ω‖ ∂μ ≤ ∫ ω, (1 + (M m ω)^2) ∂μ :=
            integral_mono (hMint m).norm (integrable_const _ |>.add i1) (fun ω => by
              simp only [Real.norm_eq_abs]
              nlinarith [sq_abs (M m ω), abs_nonneg (M m ω)])
        _ = 1 + ∫ ω, (M m ω)^2 ∂μ := by
            rw [integral_add (integrable_const _) i1]; simp
        _ ≤ 1 + B^2 := by
            have := hsq m
            have h6 : B^2 * (1/2 - 1/((m:ℝ)+2)) ≤ B^2 := by
              have : (1:ℝ)/2 - 1/((m:ℝ)+2) ≤ 1 := by
                have : (0:ℝ) ≤ 1/((m:ℝ)+2) := by positivity
                linarith
              nlinarith [sq_nonneg B]
            linarith
    exact ENNReal.ofReal_le_ofReal this
  have := hmart.submartingale.ae_tendsto_limitProcess hL1
  filter_upwards [this] with ω hω
  exact ⟨_, hω⟩

open PolarizedLearning

theorem consump_conv {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (v : ℕ → Ω → ℝ)
    (hv01 : ∀ t ω, v t ω = 0 ∨ v t ω = 1) (hadapt : Adapted ℱ v)
    (k : ℝ → ℝ) (hk : ContinuousOn k (Set.Icc 0 1))
    (hlaw : ∀ t : ℕ, 2 ≤ t →
      μ[v t | ℱ (t - 1)] =ᵐ[μ] fun ω => k (viewCount v t ω / (t : ℝ))) :
    ∀ᵐ ω ∂μ, ∃ xInf ∈ Set.Icc (0 : ℝ) 1, k xInf = xInf ∧
      Tendsto (fun t : ℕ => viewCount v t ω / ((t : ℝ) - 1)) atTop (𝓝 xInf) ∧
      Tendsto (fun t : ℕ => viewCount v t ω / (t : ℝ)) atTop (𝓝 xInf) := by
  classical
  have hv0 : ∀ t ω, 0 ≤ v t ω := fun t ω => by rcases hv01 t ω with h | h <;> simp [h]
  have hv1 : ∀ t ω, v t ω ≤ 1 := fun t ω => by rcases hv01 t ω with h | h <;> simp [h]
  have hvm : ∀ s, StronglyMeasurable[ℱ s] (v s) := fun s => (hadapt s).stronglyMeasurable
  -- the clamped function
  set kk : ℝ → ℝ := fun x => k (proj01 x) with hkk
  have hproj : Continuous proj01 := by unfold proj01; fun_prop
  have hproj_mem : ∀ x, proj01 x ∈ Set.Icc (0:ℝ) 1 := fun x =>
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hproj_id : ∀ x ∈ Set.Icc (0:ℝ) 1, proj01 x = x := fun x hx => by
    unfold proj01; rw [max_eq_left hx.1, min_eq_left hx.2]
  have hkkc : Continuous kk := hk.comp_continuous hproj hproj_mem
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  have hkkb : ∀ x, |kk x| ≤ C := fun x => by simpa [hkk, Real.norm_eq_abs] using hC _ (hproj_mem x)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hkkb 0)
  -- view counts
  set y : ℕ → Ω → ℝ := fun t ω => viewCount v t ω / (t : ℝ) with hy
  have hvc_nonneg : ∀ t ω, 0 ≤ viewCount v t ω := fun t ω =>
    Finset.sum_nonneg (fun s _ => hv0 s ω)
  have hvc_le : ∀ t ω, viewCount v t ω ≤ (t:ℝ) := fun t ω => by
    unfold viewCount
    calc ∑ s ∈ Finset.Ico 1 t, v s ω ≤ ∑ s ∈ Finset.Ico 1 t, (1:ℝ) :=
          Finset.sum_le_sum (fun s _ => hv1 s ω)
      _ = ((t - 1 : ℕ) : ℝ) := by simp
      _ ≤ t := by exact_mod_cast Nat.sub_le t 1
  have hyI : ∀ t ω, y t ω ∈ Set.Icc (0:ℝ) 1 := fun t ω => by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [hy]
    · have htp : (0:ℝ) < t := by exact_mod_cast ht
      exact ⟨div_nonneg (hvc_nonneg t ω) htp.le, (div_le_one htp).2 (hvc_le t ω)⟩
  have hvcm : ∀ t, StronglyMeasurable[ℱ (t - 1)] (viewCount v t) := by
    intro t
    have hrw : viewCount v t = ∑ s ∈ Finset.Ico 1 t, v s := by
      funext ω; simp [viewCount, Finset.sum_apply]
    rw [hrw]
    refine Finset.stronglyMeasurable_sum (m := ℱ (t - 1)) _ ?_
    intro s hs
    have := Finset.mem_Ico.1 hs
    exact (hvm s).mono (ℱ.mono (by omega))
  -- the martingale differences
  let G : Filtration ℕ mΩ := ⟨fun m => ℱ (m + 1), fun i j h => ℱ.mono (by omega), fun i => ℱ.le _⟩
  set η : ℕ → Ω → ℝ := fun j ω => v (j + 2) ω - kk (y (j + 2) ω) with hη
  have hym : ∀ j, StronglyMeasurable[ℱ (j + 1)] (fun ω => kk (y (j + 2) ω)) := by
    intro j
    have h1 := (hvcm (j + 2))
    have h2 : StronglyMeasurable[ℱ (j + 1)] (fun ω => viewCount v (j + 2) ω / ((j + 2 : ℕ) : ℝ)) := by
      have := StronglyMeasurable.const_mul (mα := ℱ (j + 1)) h1 (((j + 2 : ℕ) : ℝ)⁻¹)
      convert this using 1
      funext ω; simp [div_eq_inv_mul]
    exact hkkc.comp_stronglyMeasurable h2
  have hmeas : ∀ j, StronglyMeasurable[G (j+1)] (η j) := by
    intro j
    refine StronglyMeasurable.sub (hvm (j + 2)) ?_
    exact (hym j).mono (ℱ.mono (by omega))
  have hbd : ∀ j ω, |η j ω| ≤ 1 + C := by
    intro j ω
    simp only [hη]
    calc |v (j + 2) ω - kk (y (j + 2) ω)| ≤ |v (j + 2) ω| + |kk (y (j + 2) ω)| := abs_sub _ _
      _ ≤ 1 + C := by
        have := hv0 (j + 2) ω; have := hv1 (j + 2) ω
        rw [abs_of_nonneg (hv0 _ _)]; linarith [hkkb (y (j + 2) ω)]
  have hmd : ∀ j, μ[η j | G j] =ᵐ[μ] 0 := by
    intro j
    have hvi : Integrable (v (j + 2)) μ :=
      Integrable.of_bound ((hvm (j + 2)).mono (ℱ.le _)).aestronglyMeasurable 1
        (Eventually.of_forall (fun ω => by
          simp only [Real.norm_eq_abs]; rw [abs_of_nonneg (hv0 _ _)]; exact hv1 _ _))
    have hki : Integrable (fun ω => kk (y (j + 2) ω)) μ :=
      Integrable.of_bound ((hym j).mono (ℱ.le _)).aestronglyMeasurable C
        (Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hkkb _))
    have h1 := condExp_sub (m := ℱ (j + 1)) hvi hki
    have h2 : μ[fun ω => kk (y (j + 2) ω) | ℱ (j + 1)] = fun ω => kk (y (j + 2) ω) :=
      condExp_of_stronglyMeasurable (ℱ.le _) (hym j) hki
    have h3 := hlaw (j + 2) (by omega)
    filter_upwards [h1, h3] with ω a b
    show μ[fun ω => v (j + 2) ω - kk (y (j + 2) ω) | ℱ (j + 1)] ω = 0
    refine a.trans ?_
    rw [Pi.sub_apply, h2]
    have hb : μ[v (j + 2) | ℱ (j + 1)] ω = k (viewCount v (j + 2) ω / ((j + 2 : ℕ) : ℝ)) := b
    rw [hb]
    have hkk' : kk (y (j + 2) ω) = k (y (j + 2) ω) := by
      simp only [hkk]; rw [hproj_id _ (hyI (j + 2) ω)]
    show k (viewCount v (j + 2) ω / ((j + 2 : ℕ) : ℝ)) - kk (y (j + 2) ω) = 0
    rw [hkk']; exact sub_self _
  have hmart := mart_conv μ G η (1 + C) (by linarith) hmeas hbd hmd
  filter_upwards [hmart] with ω hω
  obtain ⟨L, hL⟩ := hω
  set Y : ℕ → ℝ := fun t => y t ω with hY
  set e : ℕ → ℝ := fun i => if 2 ≤ i then η (i - 2) ω / ((i:ℝ) + 1) else 0 with he
  have hdiff : ∀ i, 1 ≤ i → Y (i+1) - Y i = (v i ω - Y i) / ((i:ℝ) + 1) := by
    intro i hi
    have hvc : viewCount v (i+1) ω = viewCount v i ω + v i ω := by
      unfold viewCount; rw [Finset.sum_Ico_succ_top hi]
    have hip : (0:ℝ) < i := by exact_mod_cast hi
    simp only [hY, hy]
    rw [hvc]; push_cast
    field_simp
    ring
  have hYI : ∀ i, Y i ∈ Set.Icc (0:ℝ) 1 := fun i => hyI i ω
  have hrec : ∀ i, 2 ≤ i → Y (i+1) - Y i = (k (Y i) - Y i) / ((i:ℝ) + 1) + e i := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    rw [hdiff (j+2) (by omega)]
    have hv : v (j+2) ω = η j ω + k (Y (j+2)) := by
      have : kk (y (j + 2) ω) = k (Y (j+2)) := by
        simp only [hkk]; rw [hproj_id _ (hYI (j+2))]
      simp only [hη]; rw [this]; ring
    have he2 : e (j+2) = η j ω / (((j+2 : ℕ) : ℝ) + 1) := by simp [he]
    rw [hv, he2]
    ring
  have hstep : Tendsto (fun i => Y (i+1) - Y i) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with i hi
    rw [hdiff i hi, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]
    have := hv0 i ω; have := hv1 i ω; have := (hYI i).1; have := (hYI i).2
    constructor <;> linarith
  have hC : CauchySeq (fun m => ∑ i ∈ Finset.range m, e i) := by
    apply Filter.Tendsto.cauchySeq (x := L)
    rw [← tendsto_add_atTop_iff_nat 2]
    refine hL.congr (fun n => ?_)
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : e 0 = 0 := by simp [he]
    have h1 : e 1 = 0 := by simp [he]
    rw [h0, h1, add_zero, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : e (i+2) = η i ω / (((i+2 : ℕ) : ℝ) + 1) := by simp [he]
    rw [this]; push_cast; ring_nf
  obtain ⟨x, hx, hkx, hT⟩ := det_conv Y k hk e hYI hrec hstep hC
  refine ⟨x, hx, hkx, ?_, hT⟩
  have h1 : Tendsto (fun t : ℕ => ((t:ℝ) - 1)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have h2 := hT.mul (tendsto_const_nhds (x := (1:ℝ)).add h1)
  simp only [add_zero, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with t ht
  have ht1 : (t:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have ht0 : (t:ℝ) ≠ 0 := by
    have : (2:ℝ) ≤ t := by exact_mod_cast ht
    linarith
  simp only [hY, hy]
  field_simp
  ring

lemma theta_bounds (P : Params) (π u : ℝ) (hπ : π ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    P.L - P.p ≤ theta P π u ∧ theta P π u ≤ P.H + P.p := by
  unfold theta
  obtain ⟨h0, h1⟩ := hπ
  obtain ⟨h2, h3⟩ := hu
  have hLH := P.hLH
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hLH.le) h0,
    mul_nonneg (sub_nonneg.2 hLH.le) (sub_nonneg.2 h1), mul_nonneg P.hp.le h2,
    mul_nonneg P.hp.le (sub_nonneg.2 h3)]

lemma B0_u (P : Params) {b : ℝ × ℝ} (hb : b ∈ B0 P) : b.2 ∈ Set.Icc (0:ℝ) 1 := by
  have h := hb.2
  have := P.hlo; have := P.hhi
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma gibbs (x t : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    x * Real.log t + (1 - x) * Real.log (1 - t) ≤ x * Real.log x + (1 - x) * Real.log (1 - x) := by
  have h1 : Real.log (t / x) ≤ t / x - 1 := Real.log_le_sub_one_of_pos (div_pos ht0 hx0)
  have h2 : Real.log ((1-t)/(1-x)) ≤ (1-t)/(1-x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  rw [Real.log_div ht0.ne' hx0.ne'] at h1
  rw [Real.log_div (by linarith) (by linarith)] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hx0.le
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - x)
  have e1 : x * (t/x - 1) = t - x := by field_simp
  have e2 : (1-x) * ((1-t)/(1-x) - 1) = x - t := by
    have : (1 - x) ≠ 0 := by linarith
    field_simp; ring
  rw [e1] at h3
  rw [e2] at h4
  nlinarith

lemma ml_mem (P : Params) (π0 u0 : ℝ) (hb : (π0, u0) ∈ B0 P) :
    (π0, u0) ∈ mlSet P (theta P π0 u0) := by
  refine ⟨hb, fun b' hb' => ?_⟩
  have hbd0 := theta_bounds P π0 u0 hb.1 (B0_u P hb)
  have hbd1 := theta_bounds P b'.1 b'.2 hb'.1 (B0_u P hb')
  have hLp := P.hLp
  have hHp := P.hHp
  unfold normLoglik
  exact gibbs _ _ (by linarith) (by linarith) (by linarith) (by linarith)

lemma pi_mem (P : Params) (π0 u0 : ℝ) (hb : (π0, u0) ∈ B0 P) : π0 ∈ Pi P (theta P π0 u0) :=
  ⟨(π0, u0), ml_mem P π0 u0 hb, rfl⟩

lemma Pi_sub (P : Params) (x : ℝ) : Pi P x ⊆ Set.Icc (0:ℝ) 1 := by
  rintro _ ⟨b, hb, rfl⟩
  exact hb.1.1

lemma den_pos (al π : ℝ) (h1 : 1/2 < al) (h2 : al < 1) (hπ : π ∈ Set.Icc (0:ℝ) 1) :
    0 < π * al + (1 - π) * (1 - al) ∧ 0 < π * (1 - al) + (1 - π) * al := by
  obtain ⟨a, b⟩ := hπ
  constructor <;> nlinarith

lemma g_bounds (al π : ℝ) (h1 : 1/2 < al) (h2 : al < 1) (hπ : π ∈ Set.Icc (0:ℝ) 1) (r : Quality) :
    0 ≤ g al π r ∧ g al π r ≤ 1 := by
  obtain ⟨d1, d2⟩ := den_pos al π h1 h2 hπ
  obtain ⟨a, b⟩ := hπ
  cases r
  · unfold g
    refine ⟨div_nonneg (by nlinarith) d1.le, (div_le_one d1).2 (by nlinarith)⟩
  · unfold g
    refine ⟨div_nonneg (by nlinarith) d2.le, (div_le_one d2).2 (by nlinarith)⟩

lemma f_range (al π : ℝ) (h1 : 1/2 < al) (h2 : al < 1) (hπ : π ∈ Set.Icc (0:ℝ) 1) (q : Quality) :
    0 ≤ f al π q ∧ f al π q ≤ 1 := by
  have gH := g_bounds al π h1 h2 hπ .high
  have gL := g_bounds al π h1 h2 hπ .low
  cases q
  · unfold f; constructor <;> nlinarith [gH.1, gH.2, gL.1, gL.2]
  · unfold f; constructor <;> nlinarith [gH.1, gH.2, gL.1, gL.2]

lemma f_high_eq (al π : ℝ) (h1 : 1/2 < al) (h2 : al < 1) (hπ : π ∈ Set.Icc (0:ℝ) 1)
    (h : f al π .high = 1) : π = 1 := by
  have gH := g_bounds al π h1 h2 hπ .high
  have gL := g_bounds al π h1 h2 hπ .low
  have : g al π .high = 1 := by
    unfold f at h
    nlinarith [gH.1, gH.2, gL.1, gL.2]
  obtain ⟨d1, d2⟩ := den_pos al π h1 h2 hπ
  unfold g at this
  rw [div_eq_one_iff_eq d1.ne'] at this
  have : (1 - π) * (1 - al) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

lemma f_low_eq (al π : ℝ) (h1 : 1/2 < al) (h2 : al < 1) (hπ : π ∈ Set.Icc (0:ℝ) 1)
    (h : f al π .low = 0) : π = 0 := by
  have gH := g_bounds al π h1 h2 hπ .high
  have gL := g_bounds al π h1 h2 hπ .low
  have : g al π .low = 0 := by
    unfold f at h
    nlinarith [gH.1, gH.2, gL.1, gL.2]
  obtain ⟨d1, d2⟩ := den_pos al π h1 h2 hπ
  unfold g at this
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact h
    · linarith
  · linarith

lemma ae_Icc (P : Params) (Ψ : ℝ → Measure ℝ) (hΨ : IsBeliefKernel P Ψ) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) : ∀ᵐ π ∂(Ψ x), π ∈ Set.Icc (0:ℝ) 1 := by
  have := hΨ.1 x
  have hPi1 := hΨ.2 x hx
  rw [ae_iff]
  have : Ψ x (Set.Icc (0:ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff measurableSet_Icc]
    exact le_antisymm prob_le_one (hPi1 ▸ measure_mono (Pi_sub P x))
  exact this

lemma f_meas (al : ℝ) (q : Quality) : Measurable (fun π => f al π q) := by
  cases q <;> (unfold f g; fun_prop)

lemma f_int (P : Params) (Ψ : ℝ → Measure ℝ) (hΨ : IsBeliefKernel P Ψ) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (q : Quality) : Integrable (fun π => f P.al π q) (Ψ x) := by
  have := hΨ.1 x
  refine Integrable.of_bound (f_meas P.al q).aestronglyMeasurable 1 ?_
  filter_upwards [ae_Icc P Ψ hΨ x hx] with π hπ
  have := f_range P.al π P.hal_lo P.hal_hi hπ q
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

lemma int_range (P : Params) (Ψ : ℝ → Measure ℝ) (hΨ : IsBeliefKernel P Ψ) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (q : Quality) :
    0 ≤ ∫ π, f P.al π q ∂(Ψ x) ∧ ∫ π, f P.al π q ∂(Ψ x) ≤ 1 := by
  have := hΨ.1 x
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_Icc P Ψ hΨ x hx] with π hπ
    exact (f_range P.al π P.hal_lo P.hal_hi hπ q).1
  · calc ∫ π, f P.al π q ∂(Ψ x) ≤ ∫ π, (1:ℝ) ∂(Ψ x) :=
          integral_mono_ae (f_int P Ψ hΨ x hx q) (integrable_const _) (by
            filter_upwards [ae_Icc P Ψ hΨ x hx] with π hπ
            exact (f_range P.al π P.hal_lo P.hal_hi hπ q).2)
      _ = 1 := by simp

lemma int_high_lt (P : Params) (Ψ : ℝ → Measure ℝ) (hΨ : IsBeliefKernel P Ψ)
    (hA1 : Assumption1 P Ψ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h1 : 1 ∈ Pi P x) (h2 : ∃ π' ∈ Pi P x, π' < 1) :
    ∫ π, f P.al π .high ∂(Ψ x) < 1 := by
  have := hΨ.1 x
  have hIcc := ae_Icc P Ψ hΨ x hx
  have hint := f_int P Ψ hΨ x hx .high
  by_contra hge
  have heq : ∫ π, f P.al π .high ∂(Ψ x) = 1 := le_antisymm (int_range P Ψ hΨ x hx .high).2 (not_lt.1 hge)
  have h0 : ∀ᵐ π ∂(Ψ x), f P.al π .high = 1 := by
    have h3 : ∫ π, (1 - f P.al π .high) ∂(Ψ x) = 0 := by
      rw [integral_sub (integrable_const _) hint]; simp [heq]
    have h4 := (integral_eq_zero_iff_of_nonneg_ae
      (hIcc.mono fun π hπ => sub_nonneg.2 (f_range P.al π P.hal_lo P.hal_hi hπ .high).2)
      ((integrable_const (1:ℝ)).sub hint)).1 h3
    filter_upwards [h4] with π hπ
    simp only [Pi.zero_apply] at hπ
    linarith
  have hae1 : ∀ᵐ π ∂(Ψ x), π = 1 := by
    filter_upwards [h0, hIcc] with π a b
    exact f_high_eq P.al π P.hal_lo P.hal_hi b a
  have hbdd : BddAbove (Pi P x) := ⟨1, fun π hπ => (Pi_sub P x hπ).2⟩
  have hbddb : BddBelow (Pi P x) := ⟨0, fun π hπ => (Pi_sub P x hπ).1⟩
  have hplus1 : 1 ≤ piPlus P x := le_csSup hbdd h1
  have hplus2 : piPlus P x ≤ 1 := csSup_le ⟨1, h1⟩ (fun π hπ => (Pi_sub P x hπ).2)
  have hminus : piMinus P x < 1 := by
    obtain ⟨π', hπ', hlt⟩ := h2
    exact lt_of_le_of_lt (csInf_le hbddb hπ') hlt
  have hpos := hA1 x hx (by linarith)
  have hnull : Ψ x (Set.Ioo (piMinus P x) (piPlus P x)) = 0 :=
    measure_mono_null (fun π hπ => by
      simp only [Set.mem_ofPred_eq]
      intro h; have := hπ.2; linarith) (ae_iff.1 hae1)
  exact hpos.ne' hnull

lemma int_low_pos (P : Params) (Ψ : ℝ → Measure ℝ) (hΨ : IsBeliefKernel P Ψ)
    (hA1 : Assumption1 P Ψ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h1 : 0 ∈ Pi P x) (h2 : ∃ π' ∈ Pi P x, 0 < π') :
    0 < ∫ π, f P.al π .low ∂(Ψ x) := by
  have := hΨ.1 x
  have hIcc := ae_Icc P Ψ hΨ x hx
  have hint := f_int P Ψ hΨ x hx .low
  by_contra hge
  have heq : ∫ π, f P.al π .low ∂(Ψ x) = 0 := le_antisymm (not_lt.1 hge) (int_range P Ψ hΨ x hx .low).1
  have h0 : ∀ᵐ π ∂(Ψ x), f P.al π .low = 0 := by
    have h4 := (integral_eq_zero_iff_of_nonneg_ae
      (hIcc.mono fun π hπ => (f_range P.al π P.hal_lo P.hal_hi hπ .low).1) hint).1 heq
    filter_upwards [h4] with π hπ
    simpa using hπ
  have hae1 : ∀ᵐ π ∂(Ψ x), π = 0 := by
    filter_upwards [h0, hIcc] with π a b
    exact f_low_eq P.al π P.hal_lo P.hal_hi b a
  have hbdd : BddAbove (Pi P x) := ⟨1, fun π hπ => (Pi_sub P x hπ).2⟩
  have hbddb : BddBelow (Pi P x) := ⟨0, fun π hπ => (Pi_sub P x hπ).1⟩
  have hminus1 : piMinus P x ≤ 0 := csInf_le hbddb h1
  have hminus2 : 0 ≤ piMinus P x := le_csInf ⟨0, h1⟩ (fun π hπ => (Pi_sub P x hπ).1)
  have hplus : 0 < piPlus P x := by
    obtain ⟨π', hπ', hlt⟩ := h2
    exact lt_of_lt_of_le hlt (le_csSup hbdd hπ')
  have hpos := hA1 x hx (by linarith)
  have hnull : Ψ x (Set.Ioo (piMinus P x) (piPlus P x)) = 0 :=
    measure_mono_null (fun π hπ => by
      simp only [Set.mem_ofPred_eq]
      intro h; have := hπ.1; linarith) (ae_iff.1 hae1)
  exact hpos.ne' hnull

lemma exists_s (P : Params) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ (P.H - P.L) * s / (2 * P.p) ≤ P.eps := by
  have hHL : 0 < P.H - P.L := sub_pos.2 P.hLH
  have hp := P.hp
  have he := P.heps
  refine ⟨min 1 (2 * P.p * P.eps / (P.H - P.L)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have h := min_le_right (1:ℝ) (2 * P.p * P.eps / (P.H - P.L))
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h hHL.le
  rw [mul_div_cancel₀ _ hHL.ne'] at this
  nlinarith

lemma avg_high (P : Params) (Ψ : ℝ → Measure ℝ) (hΨ : IsBeliefKernel P Ψ)
    (hA1 : Assumption1 P Ψ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hfix : meanConsumption P .high Ψ x = x) : avgQuality P .high Ψ x < P.H := by
  by_contra hge
  rw [not_lt] at hge
  have hHL : 0 < P.H - P.L := sub_pos.2 P.hLH
  have hI := (int_range P Ψ hΨ x hx .high).2
  have hav : avgQuality P .high Ψ x = P.L + (P.H - P.L) * ∫ π, f P.al π .high ∂(Ψ x) := rfl
  have hI1 : ∫ π, f P.al π .high ∂(Ψ x) = 1 := by
    refine le_antisymm hI ?_
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_pos hHL (sub_pos.2 hlt)]
  have hxe : x = P.H + P.p * (2 * P.u - 1) := by
    have : meanConsumption P .high Ψ x = avgQuality P .high Ψ x + P.p * (2 * P.u - 1) := rfl
    rw [hav, hI1] at this
    linarith
  have hp := P.hp
  have hu0 := P.hu0; have hu1 := P.hu1; have he := P.heps
  have hb1 : ((1:ℝ), P.u) ∈ B0 P :=
    ⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith, by linarith⟩⟩
  have hth1 : theta P 1 P.u = x := by unfold theta; rw [hxe]; ring
  have m1 := pi_mem P 1 P.u hb1
  rw [hth1] at m1
  obtain ⟨s, hs0, hs1, hse⟩ := exists_s P
  have hb2 : ((1 - s), P.u + (P.H - P.L) * s / (2 * P.p)) ∈ B0 P := by
    refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
    · have : 0 ≤ (P.H - P.L) * s / (2 * P.p) := by positivity
      linarith
    · linarith
  have hth2 : theta P (1 - s) (P.u + (P.H - P.L) * s / (2 * P.p)) = x := by
    unfold theta; rw [hxe]; field_simp; ring
  have m2 := pi_mem P _ _ hb2
  rw [hth2] at m2
  have := int_high_lt P Ψ hΨ hA1 x hx m1 ⟨_, m2, by linarith⟩
  linarith

lemma avg_low (P : Params) (Ψ : ℝ → Measure ℝ) (hΨ : IsBeliefKernel P Ψ)
    (hA1 : Assumption1 P Ψ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hfix : meanConsumption P .low Ψ x = x) : P.L < avgQuality P .low Ψ x := by
  by_contra hge
  rw [not_lt] at hge
  have hHL : 0 < P.H - P.L := sub_pos.2 P.hLH
  have hI := (int_range P Ψ hΨ x hx .low).1
  have hav : avgQuality P .low Ψ x = P.L + (P.H - P.L) * ∫ π, f P.al π .low ∂(Ψ x) := rfl
  have hI1 : ∫ π, f P.al π .low ∂(Ψ x) = 0 := by
    refine le_antisymm ?_ hI
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_pos hHL hlt]
  have hxe : x = P.L + P.p * (2 * P.u - 1) := by
    have : meanConsumption P .low Ψ x = avgQuality P .low Ψ x + P.p * (2 * P.u - 1) := rfl
    rw [hav, hI1] at this
    linarith
  have hp := P.hp
  have hu0 := P.hu0; have hu1 := P.hu1; have he := P.heps
  have hb1 : ((0:ℝ), P.u) ∈ B0 P :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩⟩
  have hth1 : theta P 0 P.u = x := by unfold theta; rw [hxe]; ring
  have m1 := pi_mem P 0 P.u hb1
  rw [hth1] at m1
  obtain ⟨s, hs0, hs1, hse⟩ := exists_s P
  have hb2 : (s, P.u - (P.H - P.L) * s / (2 * P.p)) ∈ B0 P := by
    refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
    · linarith
    · have : 0 ≤ (P.H - P.L) * s / (2 * P.p) := by positivity
      linarith
  have hth2 : theta P s (P.u - (P.H - P.L) * s / (2 * P.p)) = x := by
    unfold theta; rw [hxe]; field_simp; ring
  have m2 := pi_mem P _ _ hb2
  rw [hth2] at m2
  have := int_low_pos P Ψ hΨ hA1 x hx m1 ⟨_, m2, hs0⟩
  linarith

lemma yt_mem {Ω : Type*} (v : ℕ → Ω → ℝ) (hv01 : ∀ t ω, v t ω = 0 ∨ v t ω = 1) (t : ℕ) (ω : Ω) :
    viewCount v t ω / (t:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  have hv0 : ∀ t ω, 0 ≤ v t ω := fun t ω => by rcases hv01 t ω with h | h <;> simp [h]
  have hv1 : ∀ t ω, v t ω ≤ 1 := fun t ω => by rcases hv01 t ω with h | h <;> simp [h]
  have hvc_nonneg : 0 ≤ viewCount v t ω := Finset.sum_nonneg (fun s _ => hv0 s ω)
  have hvc_le : viewCount v t ω ≤ (t:ℝ) := by
    unfold viewCount
    calc ∑ s ∈ Finset.Ico 1 t, v s ω ≤ ∑ s ∈ Finset.Ico 1 t, (1:ℝ) :=
          Finset.sum_le_sum (fun s _ => hv1 s ω)
      _ = ((t - 1 : ℕ) : ℝ) := by simp
      _ ≤ t := by exact_mod_cast Nat.sub_le t 1
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have htp : (0:ℝ) < t := by exact_mod_cast ht
    exact ⟨div_nonneg hvc_nonneg htp.le, (div_le_one htp).2 hvc_le⟩

theorem solution (P : Params) (q : Quality) (Ψ : ℝ → Measure ℝ)
    (hΨ : IsBeliefKernel P Ψ) (hA1 : Assumption1 P Ψ)
    (hcont : ContinuousOn (fun x => ∫ π, f P.al π q ∂(Ψ x)) (Set.Icc 0 1))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (v : ℕ → Ω → ℝ)
    (hv01 : ∀ t ω, v t ω = 0 ∨ v t ω = 1) (hadapt : Adapted ℱ v)
    (hlaw : ∀ t : ℕ, 2 ≤ t →
      μ[v t | ℱ (t - 1)] =ᵐ[μ] fun ω => meanConsumption P q Ψ (viewCount v t ω / (t : ℝ))) :
    ∃ QInf : Ω → ℝ, ∀ᵐ ω ∂μ,
      Tendsto (fun t : ℕ => avgQuality P q Ψ (viewCount v t ω / (t : ℝ))) atTop (𝓝 (QInf ω)) ∧
      (q = .high → QInf ω < P.H) ∧ (q = .low → P.L < QInf ω) := by
  have hav : ContinuousOn (avgQuality P q Ψ) (Set.Icc 0 1) := by
    unfold avgQuality; exact continuousOn_const.add (continuousOn_const.mul hcont)
  have hk : ContinuousOn (meanConsumption P q Ψ) (Set.Icc 0 1) := by
    unfold meanConsumption
    exact hav.add continuousOn_const
  have h := consump_conv μ ℱ v hv01 hadapt (meanConsumption P q Ψ) hk hlaw
  refine ⟨fun ω => avgQuality P q Ψ (limUnder atTop (fun t : ℕ => viewCount v t ω / (t : ℝ))), ?_⟩
  filter_upwards [h] with ω hω
  obtain ⟨x, hx, hfix, _, hT⟩ := hω
  have hlim : limUnder atTop (fun t : ℕ => viewCount v t ω / (t : ℝ)) = x := hT.limUnder_eq
  simp only [hlim]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hav x hx).tendsto
    exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨hT, Eventually.of_forall (fun t => yt_mem v hv01 t ω)⟩)
  · intro hq; subst hq; exact avg_high P Ψ hΨ hA1 x hx hfix
  · intro hq; subst hq; exact avg_low P Ψ hΨ hA1 x hx hfix
