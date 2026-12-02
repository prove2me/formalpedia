-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_3_compensator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:08:18.727929+00:00
-- url     : https://prove2.me/submissions/e7043af4-b750-4e67-9e38-0b46649c23e6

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
import Theorems.hex_48.hex_27.Thm_RankBasedSDI_LoadBalancing_lemma_4_3_routing_compensator
import Theorems.hex_63.hex_64.Thm_RankBasedSDI_LoadBalancing_lemma_4_3_poisson_martingale
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_l43c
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

variable {N : ℕ}
/-! ### Interval integrability of the rank-based integrand -/

theorem pint {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) (ω : Ω)
    (i : Fin N) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x => S.p (rank (fun j => S.X n j ω x) i)) volume a b := by
  set q : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω x) i) with hq
  set q' : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω (max x 0)) i) with hq'
  have hq'm : Measurable q' := by
    have h1 : Measurable (fun x : ℝ => fun j => S.X n j ω (max x 0)) :=
      measurable_pi_lambda _ fun j => cadlag_measurable_max _ (S.X_cadlag n j ω)
    exact (measurable_of_countable S.p).comp ((meas_rank i).comp h1)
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

theorem incr_I {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) (ω : Ω) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    0 ≤ (∫ x in (0 : ℝ)..u, S.p (rank (fun j => S.X n j ω x) i)) -
        ∫ x in (0 : ℝ)..s, S.p (rank (fun j => S.X n j ω x) i) ∧
      (∫ x in (0 : ℝ)..u, S.p (rank (fun j => S.X n j ω x) i)) -
        ∫ x in (0 : ℝ)..s, S.p (rank (fun j => S.X n j ω x) i) ≤ u - s := by
  have hu : 0 ≤ u := hs.trans hsu
  rw [intervalIntegral.integral_interval_sub_left (pint S n ω i 0 u le_rfl hu)
    (pint S n ω i 0 s le_rfl hs)]
  constructor
  · exact intervalIntegral.integral_nonneg hsu (fun x _ => S.p_nonneg _)
  · have := intervalIntegral.integral_mono_on hsu (pint S n ω i s u hs hu)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => p_le_one S _)
    simpa using this

structure CountPath (a : ℝ → ℝ) : Prop where
  zero : a 0 = 0
  nat : ∀ w, 0 ≤ w → ∃ k : ℕ, a w = k
  mono : MonotoneOn a (Set.Ici 0)
  rc : ∀ w, 0 ≤ w → ContinuousWithinAt a (Set.Ici w) w
  unit : ∀ s, 0 < s → ∃ v, 0 ≤ v ∧ v < s ∧ ∀ w ∈ Set.Ico v s, a s ≤ a w + 1

noncomputable def tau (a : ℝ → ℝ) (k : ℕ) : ℝ := sInf {w : ℝ | 0 ≤ w ∧ (k : ℝ) ≤ a w}

theorem tau_spec {a : ℝ → ℝ} (h : CountPath a) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk1 : 1 ≤ k)
    (hkt : (k : ℝ) ≤ a t) :
    0 < tau a k ∧ tau a k ≤ t ∧ a (tau a k) = k ∧ ∀ w, 0 ≤ w → w < tau a k → a w + 1 ≤ k := by
  set T : Set ℝ := {w : ℝ | 0 ≤ w ∧ (k : ℝ) ≤ a w} with hT
  have hne : T.Nonempty := ⟨t, ht, hkt⟩
  have hbdd : BddBelow T := ⟨0, fun w hw => hw.1⟩
  have hτt : tau a k ≤ t := csInf_le hbdd ⟨ht, hkt⟩
  have hτ0 : 0 ≤ tau a k := le_csInf hne fun w hw => hw.1
  have hbelow : ∀ w, 0 ≤ w → w < tau a k → a w + 1 ≤ k := by
    intro w hw0 hwτ
    have hnot : w ∉ T := fun hw => absurd (csInf_le hbdd hw) (not_le.2 hwτ)
    have hlt : a w < k := by
      by_contra hc; exact hnot ⟨hw0, not_lt.1 hc⟩
    obtain ⟨kw, hkw⟩ := h.nat w hw0
    rw [hkw] at hlt ⊢
    have : kw < k := by exact_mod_cast hlt
    have : kw + 1 ≤ k := this
    exact_mod_cast this
  have hge : (k : ℝ) ≤ a (tau a k) := by
    by_contra hc
    push Not at hc
    have hev := (h.rc _ hτ0).eventually (gt_mem_nhds hc)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    obtain ⟨w, hwT, hwu⟩ := exists_lt_of_csInf_lt hne (show tau a k < u from hu)
    have hτw : tau a k ≤ w := csInf_le hbdd hwT
    have := hsub ⟨hτw, hwu⟩
    exact absurd hwT.2 (not_le.2 this)
  have hpos : 0 < tau a k := by
    rcases eq_or_lt_of_le hτ0 with h0 | h0
    · rw [← h0, h.zero] at hge
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    · exact h0
  obtain ⟨v, hv0, hvτ, hv⟩ := h.unit _ hpos
  have h1 := hv v ⟨le_rfl, hvτ⟩
  have h2 := hbelow v hv0 hvτ
  exact ⟨hpos, hτt, le_antisymm (by linarith) hge, hbelow⟩

theorem right_const (f : ℝ → ℝ) (hf : IsCadlag f) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, f w = k)
    {x : ℝ} (hx : 0 ≤ x) : ∀ᶠ w in 𝓝[≥] x, f w = f x := by
  have hc : ContinuousWithinAt f (Set.Ici x) x := hf.1 x hx
  have h2 := (hc.tendsto.sub_const (f x)).abs
  simp only [sub_self, abs_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    self_mem_nhdsWithin] with w hw hwx
  obtain ⟨kw, hkw⟩ := hnat w (hx.trans hwx)
  obtain ⟨kx, hkx⟩ := hnat x hx
  rw [hkw, hkx] at hw ⊢
  by_contra hne
  have hne' : (kw : ℤ) - kx ≠ 0 := sub_ne_zero.2 (fun e => hne (by exact_mod_cast e))
  have h1 : (1 : ℝ) ≤ |(((kw : ℤ) - kx : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne'
  push_cast at h1
  linarith


theorem nat_close {x y : ℝ} {k m : ℕ} (hx : x = k) (hy : y = m) (h : |x - y| < 1) : x = y := by
  rw [hx, hy] at h ⊢
  rw [abs_sub_lt_iff] at h
  have h1 : (k : ℝ) < m + 1 := by linarith
  have h2 : (m : ℝ) < k + 1 := by linarith
  have h1' : k < m + 1 := by exact_mod_cast h1
  have h2' : m < k + 1 := by exact_mod_cast h2
  have : k = m := by omega
  rw [this]

theorem left_ev (f : ℝ → ℝ) (hf : IsCadlag f) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, f w = k)
    {τ : ℝ} (hτ : 0 < τ) : ∀ᶠ u in 𝓝[<] τ, f u = Function.leftLim f τ := by
  obtain ⟨l, hl⟩ := hf.2 τ hτ
  have hll : Function.leftLim f τ = l := leftLim_eq_of_tendsto hl
  have h2 := (hl.sub_const l).abs
  simp only [sub_self, abs_zero] at h2
  have hev : ∀ᶠ u in 𝓝[<] τ, |f u - l| < 1 / 2 ∧ 0 < u :=
    (h2.eventually (gt_mem_nhds (by norm_num))).and
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ) fun u hu => hu.1 : ∀ᶠ u in 𝓝[<] τ, 0 < u)
  obtain ⟨lo, hlo, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  set u0 := (lo + τ) / 2 with hu0
  have hu0I : u0 ∈ Set.Ioo lo τ := ⟨by rw [hu0]; linarith [Set.mem_Iio.1 hlo],
    by rw [hu0]; linarith [Set.mem_Iio.1 hlo]⟩
  have key : ∀ u ∈ Set.Ioo lo τ, f u = f u0 := by
    intro u hu
    obtain ⟨h1, h1p⟩ := hsub hu
    obtain ⟨h2, h2p⟩ := hsub hu0I
    obtain ⟨k, hk⟩ := hnat u h1p.le
    obtain ⟨m, hm⟩ := hnat u0 h2p.le
    refine nat_close hk hm ?_
    calc |f u - f u0| = |(f u - l) - (f u0 - l)| := by ring_nf
      _ ≤ |f u - l| + |f u0 - l| := abs_sub _ _
      _ < 1 := by linarith
  have hT : Tendsto f (𝓝[<] τ) (𝓝 (f u0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (Set.mem_Iio.1 hlo)] with u hu
    exact (key u hu).symm
  have hl0 : l = f u0 := tendsto_nhds_unique hl hT
  filter_upwards [Ioo_mem_nhdsLT (Set.mem_Iio.1 hlo)] with u hu
  rw [hll, key u hu, hl0]

theorem left_ev_tuple {N : ℕ} (x : Fin N → ℝ → ℝ) (hcad : ∀ j, IsCadlag (x j))
    (hnat : ∀ j w, 0 ≤ w → ∃ k : ℕ, x j w = k) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ u in 𝓝[<] τ, (fun j => x j u) = fun j => Function.leftLim (x j) τ := by
  have := eventually_all.2 fun j => left_ev (x j) (hcad j) (hnat j) hτ
  exact this.mono fun u hu => funext hu

theorem jump_countable (f : ℝ → ℝ) (hf : IsCadlag f) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, f w = k) :
    {v : ℝ | 0 < v ∧ Function.leftLim f v ≠ f v}.Countable := by
  set J := {v : ℝ | 0 < v ∧ Function.leftLim f v ≠ f v} with hJ
  have hq : ∀ v : J, ∃ q : ℚ, (v : ℝ) < q ∧ ∀ w ∈ Set.Icc (v : ℝ) q, f w = f v := by
    intro v
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (right_const f hf hnat v.2.1.le)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (Set.mem_Ioi.1 hu)
    exact ⟨q, hq1, fun w hw => hsub ⟨hw.1, lt_of_le_of_lt hw.2 hq2⟩⟩
  choose qf hqf using hq
  have key : ∀ v w : J, (v : ℝ) < w → qf v = qf w → False := by
    intro v w hlt heq
    have hw_lt : (w : ℝ) < qf v := by rw [heq]; exact (hqf w).1
    have hconst : ∀ z ∈ Set.Ico (v : ℝ) w, f z = f v := fun z hz =>
      (hqf v).2 z ⟨hz.1, hz.2.le.trans hw_lt.le⟩
    have hfw : f w = f v := (hqf v).2 w ⟨hlt.le, hw_lt.le⟩
    have hll : Function.leftLim f w = f v := by
      refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ico_mem_nhdsLT hlt] with z hz
      exact (hconst z hz).symm
    exact w.2.2 (hll.trans hfw.symm)
  have hinj : Function.Injective qf := by
    intro v w hvw
    rcases lt_trichotomy (v : ℝ) w with h | h | h
    · exact (key v w h hvw).elim
    · exact Subtype.ext h
    · exact (key w v h hvw.symm).elim
  have : Countable J := hinj.countable
  exact Set.countable_coe_iff.1 this

/-! ### Grids -/

noncomputable def gridR (s t : ℝ) (m j : ℕ) : ℝ := s + j * ((t - s) / (m + 1))

noncomputable def phiR (s t : ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  s + ((⌈(v - s) / ((t - s) / (m + 1))⌉₊ : ℝ) - 1) * ((t - s) / (m + 1))

theorem delta_pos {s t : ℝ} (hst : s < t) (m : ℕ) : 0 < (t - s) / ((m : ℝ) + 1) := by
  have : (0 : ℝ) < m + 1 := by positivity
  exact div_pos (by linarith) this

theorem grid_zero (s t : ℝ) (m : ℕ) : gridR s t m 0 = s := by simp [gridR]

theorem grid_last {s t : ℝ} (m : ℕ) : gridR s t m (m + 1) = t := by
  unfold gridR
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem grid_succ (s t : ℝ) (m j : ℕ) :
    gridR s t m (j + 1) - gridR s t m j = (t - s) / (m + 1) := by
  unfold gridR; push_cast; ring

theorem grid_mono {s t : ℝ} (hst : s ≤ t) (m : ℕ) : Monotone (gridR s t m) := by
  intro j k hjk
  unfold gridR
  have : (0 : ℝ) ≤ (t - s) / (m + 1) := div_nonneg (by linarith) (by positivity)
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith

theorem grid_ge {s t : ℝ} (hst : s ≤ t) (m j : ℕ) : s ≤ gridR s t m j := by
  have := grid_mono hst m (Nat.zero_le j); rwa [grid_zero] at this

theorem phi_bounds {s t : ℝ} (hst : s < t) (m : ℕ) {v : ℝ} (hv : s < v) :
    phiR s t m v < v ∧ v - (t - s) / (m + 1) ≤ phiR s t m v := by
  have hΔ := delta_pos hst m
  set Δ := (t - s) / ((m : ℝ) + 1) with hΔd
  set c := (v - s) / Δ with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hΔ.le
  have hcΔ : c * Δ = v - s := by rw [hc]; field_simp
  have h1 := Nat.le_ceil c
  have h2 := Nat.ceil_lt_add_one hc0
  unfold phiR
  rw [← hΔd, ← hc]
  constructor <;> nlinarith

theorem phi_grid {s t : ℝ} (hst : s < t) (m j : ℕ) {v : ℝ} (h1 : gridR s t m j < v)
    (h2 : v ≤ gridR s t m (j + 1)) : phiR s t m v = gridR s t m j := by
  have hΔ := delta_pos hst m
  set Δ := (t - s) / ((m : ℝ) + 1) with hΔd
  have hc : ⌈(v - s) / Δ⌉₊ = j + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero j)]
    unfold gridR at h1 h2
    rw [← hΔd] at h1 h2
    push_cast at h2 ⊢
    try simp only [Nat.add_sub_cancel]
    constructor
    · rw [lt_div_iff₀ hΔ]; linarith
    · rw [div_le_iff₀ hΔ]; linarith
  unfold phiR gridR
  rw [← hΔd, hc]
  push_cast
  ring

theorem phi_tendsto {s t : ℝ} (hst : s < t) {v : ℝ} (hv : s < v) :
    Tendsto (fun m => phiR s t m v) atTop (𝓝[<] v) := by
  have hΔ : Tendsto (fun m : ℕ => (t - s) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t - s)
    simpa [div_eq_mul_inv] using this
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => (phi_bounds hst m hv).1⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m : ℕ => v - (t - s) / ((m : ℝ) + 1))
    (h := fun _ => v) ?_ tendsto_const_nhds (fun m => (phi_bounds hst m hv).2)
    (fun m => (phi_bounds hst m hv).1.le)
  simpa using (tendsto_const_nhds (x := v)).sub hΔ

theorem phi_meas (s t : ℝ) (m : ℕ) {β : Type*} [MeasurableSpace β] (G : ℝ → β) :
    Measurable (fun v => G (phiR s t m v)) := by
  have : (fun v => G (phiR s t m v)) = (fun k : ℕ => G (s + ((k : ℝ) - 1) * ((t - s) / (m + 1))))
      ∘ (fun v => ⌈(v - s) / ((t - s) / (m + 1))⌉₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Nat.measurable_ceil.comp
    ((measurable_id.sub_const s).div_const _))

/-! ### Jump-sum identity -/

theorem sum_Ioc_split (G : ℕ → ℝ) (b : ℕ → ℕ) (hb : Monotone b) (M : ℕ) :
    ∑ k ∈ Finset.Ioc (b 0) (b M), G k =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.Ioc (b j) (b (j + 1)), G k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ioc_consecutive _ (hb (Nat.zero_le M)) (hb (Nat.le_succ M))]

theorem floor_cast {a : ℝ → ℝ} (h : CountPath a) {w : ℝ} (hw : 0 ≤ w) : (⌊a w⌋₊ : ℝ) = a w := by
  obtain ⟨k, hk⟩ := h.nat w hw
  rw [hk, Nat.floor_natCast]

theorem tau_between {a : ℝ → ℝ} (h : CountPath a) {u u' : ℝ} (hu : 0 ≤ u) (huu : u ≤ u') {k : ℕ}
    (hk : k ∈ Finset.Ioc ⌊a u⌋₊ ⌊a u'⌋₊) : u < tau a k ∧ tau a k ≤ u' := by
  rw [Finset.mem_Ioc] at hk
  have hk1 : 1 ≤ k := by omega
  have hku' : (k : ℝ) ≤ a u' := by
    rw [← floor_cast h (hu.trans huu)]; exact_mod_cast hk.2
  obtain ⟨hτ0, hτu', hτk, -⟩ := tau_spec h (hu.trans huu) hk1 hku'
  refine ⟨?_, hτu'⟩
  by_contra hc
  push Not at hc
  have := h.mono (Set.mem_Ici.2 hτ0.le) (Set.mem_Ici.2 hu) hc
  rw [hτk, ← floor_cast h hu] at this
  have : k ≤ ⌊a u⌋₊ := by exact_mod_cast this
  omega

theorem jump_identity {a : ℝ → ℝ} (h : CountPath a) (F : ℝ → ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), F (gridR s t m j) * (a (gridR s t m (j + 1)) - a (gridR s t m j)) =
      ∑ k ∈ Finset.Ioc ⌊a s⌋₊ ⌊a t⌋₊, F (phiR s t m (tau a k)) := by
  set b : ℕ → ℕ := fun j => ⌊a (gridR s t m j)⌋₊ with hb
  have hg0 : ∀ j, 0 ≤ gridR s t m j := fun j => hs.trans (grid_ge hst.le m j)
  have hbm : Monotone b := by
    intro j k hjk
    exact Nat.floor_le_floor (h.mono (Set.mem_Ici.2 (hg0 j)) (Set.mem_Ici.2 (hg0 k))
      (grid_mono hst.le m hjk))
  have hb0 : b 0 = ⌊a s⌋₊ := by simp only [hb, grid_zero]
  have hbM : b (m + 1) = ⌊a t⌋₊ := by simp only [hb, grid_last]
  rw [← hb0, ← hbM, sum_Ioc_split _ b hbm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hin : ∀ k ∈ Finset.Ioc (b j) (b (j + 1)), F (phiR s t m (tau a k)) = F (gridR s t m j) := by
    intro k hk
    obtain ⟨h1, h2⟩ := tau_between h (hg0 j) (grid_mono hst.le m (Nat.le_succ j)) hk
    rw [phi_grid hst m j h1 h2]
  rw [Finset.sum_congr rfl hin, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
    Nat.cast_sub (hbm (Nat.le_succ j)), hb]
  simp only
  rw [floor_cast h (hg0 _), floor_cast h (hg0 _)]
  ring

theorem cdiff {a : ℝ → ℝ} (h : CountPath a) (G : ℕ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∑ k ∈ Finset.Icc 1 ⌊a t⌋₊, G k - ∑ k ∈ Finset.Icc 1 ⌊a s⌋₊, G k =
      ∑ k ∈ Finset.Ioc ⌊a s⌋₊ ⌊a t⌋₊, G k := by
  have hI : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [hI, hI, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _)
    (Nat.floor_le_floor (h.mono (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (hs.trans hst)) hst))]
  ring

/-! ### Riemann-sum identity -/

theorem riemann_identity (F : ℝ → ℝ) {s t : ℝ} (hst : s < t) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), F (gridR s t m j) * ((t - s) / (m + 1)) =
      ∫ v in s..t, F (phiR s t m v) := by
  have hpiece : ∀ j, Set.EqOn (fun _ => F (gridR s t m j)) (fun v => F (phiR s t m v))
      (Set.uIoc (gridR s t m j) (gridR s t m (j + 1))) := by
    intro j v hv
    rw [Set.uIoc_of_le (grid_mono hst.le m (Nat.le_succ j))] at hv
    simp only
    rw [phi_grid hst m j hv.1 hv.2]
  have hint : ∀ k < m + 1, IntervalIntegrable (fun v => F (phiR s t m v)) volume
      (gridR s t m k) (gridR s t m (k + 1)) :=
    fun k _ => IntervalIntegrable.congr (hpiece k) intervalIntegrable_const
  have h := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [grid_zero, grid_last] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv => hpiece j hv),
    intervalIntegral.integral_const, grid_succ,
    smul_eq_mul, mul_comm]

/-! ### The two limits -/

theorem det_limits {N : ℕ} {a : ℝ → ℝ} (ha : CountPath a) (x : Fin N → ℝ → ℝ)
    (hcad : ∀ j, IsCadlag (x j)) (hnat : ∀ j w, 0 ≤ w → ∃ k : ℕ, x j w = k)
    (F : (Fin N → ℝ) → ℝ) (hF : ∀ y, |F y| ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun m => ∑ j ∈ Finset.range (m + 1), F (fun l => x l (gridR s t m j)) *
        (a (gridR s t m (j + 1)) - a (gridR s t m j))) atTop
      (𝓝 (∑ k ∈ Finset.Icc 1 ⌊a t⌋₊, F (fun l => Function.leftLim (x l) (tau a k)) -
        ∑ k ∈ Finset.Icc 1 ⌊a s⌋₊, F (fun l => Function.leftLim (x l) (tau a k)))) ∧
    Tendsto (fun m => ∑ j ∈ Finset.range (m + 1), F (fun l => x l (gridR s t m j)) *
        ((t - s) / (m + 1))) atTop (𝓝 (∫ v in s..t, F (fun l => x l v))) := by
  have hconv : ∀ v, s < v → Tendsto (fun m => F (fun l => x l (phiR s t m v))) atTop
      (𝓝 (F (fun l => Function.leftLim (x l) v))) := by
    intro v hv
    refine tendsto_const_nhds.congr' ?_
    have := (phi_tendsto hst hv).eventually (left_ev_tuple x hcad hnat (hs.trans_lt hv))
    exact this.mono fun m hm => by simp only at hm ⊢; rw [hm]
  constructor
  · simp_rw [jump_identity ha (fun v => F (fun l => x l v)) hs hst, cdiff ha _ hs hst.le]
    refine tendsto_finsetSum _ fun k hk => hconv _ ?_
    exact (tau_between ha hs hst.le hk).1
  · simp_rw [riemann_identity (fun v => F (fun l => x l v)) hst]
    have hlim : Tendsto (fun m => ∫ v in s..t, F (fun l => x l (phiR s t m v))) atTop
        (𝓝 (∫ v in s..t, F (fun l => Function.leftLim (x l) v))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_)
        intervalIntegrable_const ?_
      · exact (phi_meas s t m (fun v => F (fun l => x l v))).aestronglyMeasurable
      · exact Eventually.of_forall fun v _ => by rw [Real.norm_eq_abs]; exact hF _
      · refine Eventually.of_forall fun v hv => hconv v ?_
        rw [Set.uIoc_of_le hst.le] at hv; exact hv.1
    convert hlim using 2
    refine intervalIntegral.integral_congr_ae ?_
    have hJ : (⋃ j, {v : ℝ | 0 < v ∧ Function.leftLim (x j) v ≠ x j v}).Countable :=
      Set.countable_iUnion fun j => jump_countable (x j) (hcad j) (hnat j)
    filter_upwards [hJ.ae_notMem volume] with v hv hvI
    rw [Set.uIoc_of_le hst.le] at hvI
    have hv0 : 0 < v := hs.trans_lt hvI.1
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hv
    congr 1
    funext l
    exact (hv l hv0).symm

theorem pois_shift1 (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} = (r : ℝ) * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

theorem pois_shift2 (r : ℝ≥0) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 2} =
    (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h3 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem pois_one (r : ℝ≥0) : HasSum (fun n ↦ (poissonMeasure r).real {n}) 1 := by
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

theorem pois_mean (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ (n : ℝ) * (poissonMeasure r).real {n}) (r : ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have key : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} =
      (r : ℝ) * (poissonMeasure r).real {n} := pois_shift1 r
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left (r : ℝ)

theorem pois_fact2 (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ ((n : ℝ) * ((n : ℝ) - 1)) * (poissonMeasure r).real {n}) ((r : ℝ) ^ 2) := by
  apply (hasSum_nat_add_iff' 2).mp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_mul, zero_add, sub_self, mul_zero, sub_zero]
  have key : ∀ n : ℕ, (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * (poissonMeasure r).real {n + 2} =
      (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
    intro n
    have : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact pois_shift2 r n
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left ((r : ℝ) ^ 2)


theorem pois_ge_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0}
    (hX : HasLaw X ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) P) :
    P {ω | 2 ≤ X ω} ≤ ENNReal.ofReal ((r : ℝ) ^ 2 / 2) := by
  have hmeas : MeasurableSet {x : ℝ | 2 ≤ x} := measurableSet_Ici
  rw [hX.measure_eq hmeas, Measure.map_apply (measurable_from_nat (f := fun k : ℕ => (k : ℝ)))
    hmeas]
  set f : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1) / 2 with hf
  have hf0 : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hf]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [hf]; positivity
  have hs := (pois_fact2 r).div_const 2
  simp only [poissonMeasure_real_singleton] at hs
  have hint : Integrable f (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine hs.summable.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 n)]
    simp only [hf]
    ring
  have hval : ∫ n, f n ∂(poissonMeasure r) = (r : ℝ) ^ 2 / 2 := by
    rw [integral_poissonMeasure, ← hs.tsum_eq]
    congr 1; ext n; simp only [hf, smul_eq_mul]; ring
  calc (poissonMeasure r) ((fun k : ℕ => (k : ℝ)) ⁻¹' {x : ℝ | 2 ≤ x})
      = ∫⁻ n, ((fun k : ℕ => (k : ℝ)) ⁻¹' {x : ℝ | 2 ≤ x}).indicator 1 n ∂(poissonMeasure r) :=
        (lintegral_indicator_one (MeasurableSet.of_discrete)).symm
    _ ≤ ∫⁻ n, ENNReal.ofReal (f n) ∂(poissonMeasure r) := by
        refine lintegral_mono fun n => ?_
        by_cases hn : n ∈ (fun k : ℕ => (k : ℝ)) ⁻¹' {x : ℝ | 2 ≤ x}
        · rw [Set.indicator_of_mem hn, Pi.one_apply, ENNReal.one_le_ofReal]
          have h2 : (2 : ℝ) ≤ n := hn
          simp only [hf]; nlinarith
        · rw [Set.indicator_of_notMem hn]; exact bot_le
    _ = ENNReal.ofReal (∫ n, f n ∂(poissonMeasure r)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf0)).symm
    _ = ENNReal.ofReal ((r : ℝ) ^ 2 / 2) := by rw [hval]


/-- On `[0, T]`, a Poisson process has no jump of size `≥ 2`, almost surely. -/
theorem unit_T {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ≥0} {a : Ω → ℝ → ℝ}
    (ha : IsPoissonProcess P rate a) (T : ℝ) (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ s, 0 < s → s ≤ T → ∃ v, 0 ≤ v ∧ v < s ∧ ∀ w ∈ Set.Ico v s, a ω s ≤ a ω w + 1 := by
  obtain ⟨-, hnat, hmono, -, -, hlaw⟩ := ha
  rw [ae_iff]
  set B := {ω | ¬ ∀ s, 0 < s → s ≤ T → ∃ v, 0 ≤ v ∧ v < s ∧
    ∀ w ∈ Set.Ico v s, a ω s ≤ a ω w + 1} with hB
  have hbound : ∀ m : ℕ, 0 < m →
      P B ≤ ENNReal.ofReal ((rate : ℝ) ^ 2 * T ^ 2 / (2 * m)) := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    set h : ℝ := T / m with hh
    have hh0 : 0 < h := by positivity
    have hsub : B ⊆ ⋃ k ∈ Finset.range m, {ω | 2 ≤ a ω ((k + 1 : ℕ) * h) - a ω (k * h)} := by
      intro ω hω
      simp only [hB, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hω
      obtain ⟨s, hs, hsT, hbad⟩ := hω
      set K' := ⌈s / h⌉₊ with hK'
      have hK'1 : 1 ≤ K' := Nat.one_le_iff_ne_zero.2 (by
        rw [hK']; exact (Nat.ceil_pos.2 (by positivity)).ne')
      have hK'm : K' ≤ m := by
        rw [hK']
        refine Nat.ceil_le.2 ?_
        rw [div_le_iff₀ hh0, hh]
        field_simp
        exact hsT
      have hup : s ≤ (K' : ℝ) * h := by
        have := Nat.le_ceil (s / h)
        rw [← hK'] at this
        rwa [div_le_iff₀ hh0] at this
      have hlow : ((K' - 1 : ℕ) : ℝ) * h < s := by
        have := Nat.ceil_lt_add_one (show 0 ≤ s / h by positivity)
        rw [← hK'] at this
        have e : ((K' - 1 : ℕ) : ℝ) = (K' : ℝ) - 1 := by
          rw [Nat.cast_sub hK'1]; simp
        rw [e]
        have : (K' : ℝ) - 1 < s / h := by linarith
        rwa [lt_div_iff₀ hh0] at this
      have hv0 : (0 : ℝ) ≤ ((K' - 1 : ℕ) : ℝ) * h := by positivity
      obtain ⟨w, hw, hws⟩ := hbad _ hv0 hlow
      refine Set.mem_iUnion₂.2 ⟨K' - 1, Finset.mem_range.2 (by omega), ?_⟩
      have hw0 : 0 ≤ w := hv0.trans hw.1
      have e1 : ((K' - 1 + 1 : ℕ) : ℝ) = K' := by
        rw [Nat.sub_add_cancel hK'1]
      show 2 ≤ a ω ((K' - 1 + 1 : ℕ) * h) - a ω ((K' - 1 : ℕ) * h)
      rw [e1]
      have m1 := hmono ω (Set.mem_Ici.2 hv0) (Set.mem_Ici.2 hw0) hw.1
      have m2 := hmono ω (Set.mem_Ici.2 hs.le) (Set.mem_Ici.2 (hs.le.trans hup)) hup
      obtain ⟨kw, hkw⟩ := hnat ω w hw0
      obtain ⟨ks, hks⟩ := hnat ω s hs.le
      have hgap : (kw : ℝ) + 1 < ks := by rw [← hkw, ← hks]; linarith
      have hgap' : kw + 2 ≤ ks := by
        have : kw + 1 < ks := by exact_mod_cast hgap
        omega
      have : (kw : ℝ) + 2 ≤ ks := by exact_mod_cast hgap'
      rw [hkw] at m1
      rw [hks] at m2
      linarith
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hk : ∀ k ∈ Finset.range m, P {ω | 2 ≤ a ω ((k + 1 : ℕ) * h) - a ω (k * h)} ≤
        ENNReal.ofReal (((rate : ℝ) * h) ^ 2 / 2) := by
      intro k _
      have hk0 : (0 : ℝ) ≤ k * h := by positivity
      have hkk : (k : ℝ) * h ≤ (k + 1 : ℕ) * h := by push_cast; nlinarith
      have := pois_ge_two (hlaw _ _ hk0 hkk)
      have e : ((k + 1 : ℕ) : ℝ) * h - k * h = h := by push_cast; ring
      rw [e, NNReal.coe_mul, Real.coe_toNNReal _ hh0.le] at this
      exact this
    refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hh]
    field_simp
  have hT0 : Tendsto (fun m : ℕ => ENNReal.ofReal ((rate : ℝ) ^ 2 * T ^ 2 / (2 * ((m : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal 0)) := by
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((rate : ℝ) ^ 2 * T ^ 2 / 2)
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    field_simp
  rw [ENNReal.ofReal_zero] at hT0
  refine le_antisymm (ge_of_tendsto' hT0 fun m => ?_) bot_le
  have := hbound (m + 1) (Nat.succ_pos m)
  push_cast at this
  exact this

theorem countPath_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ≥0}
    {a : Ω → ℝ → ℝ} (ha : IsPoissonProcess P rate a) : ∀ᵐ ω ∂P, CountPath (a ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ s : ℝ, 0 < s → s ≤ ((T + 1 : ℕ) : ℝ) →
      ∃ v : ℝ, 0 ≤ v ∧ v < s ∧ ∀ w ∈ Set.Ico v s, a ω s ≤ a ω w + 1 :=
    ae_all_iff.2 fun T => unit_T ha _ (by positivity)
  filter_upwards [hall] with ω hω
  obtain ⟨h0, hnat, hmono, hrc, -, -⟩ := ha
  refine ⟨h0 ω, hnat ω, hmono ω, hrc ω, fun s hs => ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_ge s
  exact hω T s hs (hT.trans (by push_cast; linarith))


/-! ### The history filtration -/

theorem hist_mono {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) : historySigma S n s ≤ historySigma S n t := by
  unfold historySigma
  exact sup_le_sup_left (biSup_mono fun v hv => hv.trans hst) _

theorem hist_le {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (t : ℝ≥0) : historySigma S n t ≤ mΩ := by
  unfold historySigma
  refine sup_le ?_ (iSup₂_le fun s _ => ?_)
  · refine Measurable.comap_le ?_
    exact measurable_pi_lambda _ fun i =>
      ((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp (S.X0m_measurable n i)).prodMk
        (S.Z_measurable n i 0)
  · refine Measurable.comap_le ?_
    have hg : Measurable (fun p : Ω × ℕ =>
        (if 1 ≤ p.2 then ((S.θ n p.2 p.1 : ℕ) + 1) else 0 : ℕ)) := by
      refine measurable_from_prod_countable_left fun k => ?_
      by_cases hk : 1 ≤ k
      · simp only [hk, if_true]
        exact (measurable_of_countable (fun x : Fin N => (x : ℕ) + 1)).comp
          (S.θ_measurable n k)
      · simp only [hk, if_false]
        exact measurable_const
    have hθ : Measurable (fun ω => (if 1 ≤ ⌊S.A0 n ω s⌋₊ then
        ((S.θ n ⌊S.A0 n ω s⌋₊ ω : ℕ) + 1) else 0 : ℕ)) :=
      hg.comp (measurable_id.prodMk (Nat.measurable_floor.comp (S.A0_measurable n s)))
    refine Measurable.prodMk (measurable_pi_lambda _ fun i => ?_)
      ((S.A0_measurable n s).prodMk hθ)
    exact (S.E_measurable n i s).prodMk ((S.A_measurable n i s).prodMk
      ((S.D_measurable n i s).prodMk ((S.X_measurable n i s).prodMk (S.T_measurable n i s))))

theorem pois_sq_sum (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ (n : ℝ) ^ 2 * (poissonMeasure r).real {n}) ((r : ℝ) ^ 2 + r) := by
  convert (pois_fact2 r).add (pois_mean r) using 1
  ext n; ring

theorem poisson_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0}
    (hX : HasLaw X ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) P) :
    Integrable (fun ω => X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = (r : ℝ) ^ 2 + r := by
  have hs := pois_sq_sum r
  simp only [poissonMeasure_real_singleton] at hs
  have hint : Integrable (fun x : ℝ => x ^ 2) ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) := by
    rw [integrable_map_measure (by fun_prop)
      (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).aemeasurable, integrable_poissonMeasure_iff]
    refine hs.summable.congr fun n => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, Nat.abs_cast]
    ring
  constructor
  · rw [← hX.map_eq] at hint
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).1 hint
  · have := hX.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    simp only [Function.comp_def] at this
    rw [this, integral_map (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).aemeasurable
      (by fun_prop), integral_poissonMeasure]
    rw [← hs.tsum_eq]
    congr 1; ext n; simp [smul_eq_mul]; ring
theorem tuple_meas {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[historySigma S n t] (fun ω => ((fun i : Fin N => (S.E n i ω s, S.A n i ω s,
      S.D n i ω s, S.X n i ω s, S.T n i ω s)), S.A0 n ω s,
      (if 1 ≤ ⌊S.A0 n ω s⌋₊ then ((S.θ n ⌊S.A0 n ω s⌋₊ ω : ℕ) + 1) else 0 : ℕ))) := by
  refine Measurable.of_comap_le ?_
  unfold historySigma
  exact le_sup_of_le_right (le_iSup₂_of_le (f := fun (v : ℝ≥0) (_ : v ≤ t) =>
    MeasurableSpace.comap (fun ω => ((fun i : Fin N => (S.E n i ω v, S.A n i ω v,
      S.D n i ω v, S.X n i ω v, S.T n i ω v)), S.A0 n ω v,
      (if 1 ≤ ⌊S.A0 n ω v⌋₊ then ((S.θ n ⌊S.A0 n ω v⌋₊ ω : ℕ) + 1) else 0 : ℕ))) inferInstance)
    s hst le_rfl)

theorem A_hist {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[historySigma S n t] (fun ω => S.A n i ω s) := by
  have h := tuple_meas S n hst
  exact (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply i).comp
    measurable_fst))).comp h

theorem X_hist {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (j : Fin N) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[historySigma S n t] (fun ω => S.X n j ω s) := by
  have h := tuple_meas S n hst
  exact (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    ((measurable_pi_apply j).comp measurable_fst))))).comp h


theorem A0_int {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun ω => S.A0 n ω t) S.P := by
  have := S.isProbability
  obtain ⟨hsq, -⟩ := poisson_sq ((S.A0_poisson n).2.2.2.2.2 0 t le_rfl ht)
  have h0 : ∀ ω, S.A0 n ω t - S.A0 n ω 0 = S.A0 n ω t := fun ω => by
    rw [(S.A0_poisson n).1 ω, sub_zero]
  simp only [h0] at hsq
  have haesm : AEStronglyMeasurable (fun ω => S.A0 n ω t) S.P :=
    (S.A0_measurable n t).aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq haesm).2 hsq).integrable one_le_two

theorem meas_comp_rank {α : Type*} [m : MeasurableSpace α] (f : Fin N → α → ℝ)
    (hf : ∀ j, Measurable (f j)) (i r : Fin N) :
    MeasurableSet {a | rank (fun j => f j a) i = r} :=
  ((meas_rank i).comp (measurable_pi_lambda _ hf)) (measurableSet_singleton r)

/-- One grid cell of the stochastic integral `∫ p_{𝓡(v-)} (dA₀ − λ₀ dv)`. -/
theorem piece {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) {s u u' : ℝ≥0} (hsu : s ≤ u) (huu : u ≤ u') {B : Set Ω}
    (hB : MeasurableSet[historySigma S n s] B) :
    ∫ ω in B, S.p (rank (fun j => S.X n j ω u) i) * (S.A0 n ω u' - S.A0 n ω u) ∂S.P =
      ∫ ω in B, S.p (rank (fun j => S.X n j ω u) i) * ((S.lam0 n : ℝ) * ((u' : ℝ) - u)) ∂S.P := by
  classical
  have := S.isProbability
  set E : Fin N → Set Ω := fun r => {ω | rank (fun j => S.X n j ω u) i = r} with hEd
  have hEh : ∀ r, MeasurableSet[historySigma S n u] (E r) := fun r =>
    @meas_comp_rank N Ω (historySigma S n u) (fun j ω => S.X n j ω u)
      (fun j => X_hist S n j le_rfl) i r
  have hE : ∀ r, MeasurableSet (E r) := fun r => hist_le S n u _ (hEh r)
  have hBu : MeasurableSet[historySigma S n u] B := hist_mono S n hsu _ hB
  have hdec : ∀ (f : Ω → ℝ) ω, S.p (rank (fun j => S.X n j ω u) i) * f ω =
      ∑ r, (E r).indicator (fun ω => S.p r * f ω) ω := by
    intro f ω
    rw [Finset.sum_eq_single (rank (fun j => S.X n j ω u) i) (fun r _ hr => ?_)
      (fun h => absurd (Finset.mem_univ _) h)]
    · rw [Set.indicator_of_mem (show ω ∈ E _ from rfl)]
    · exact Set.indicator_of_notMem (fun h => hr h.symm) _
  have hΔint : Integrable (fun ω => S.A0 n ω u' - S.A0 n ω u) S.P :=
    (A0_int S n u'.2).sub (A0_int S n u.2)
  simp_rw [hdec (fun ω => S.A0 n ω u' - S.A0 n ω u),
    hdec (fun _ => (S.lam0 n : ℝ) * ((u' : ℝ) - u))]
  rw [integral_finsetSum (f := fun r ω => (E r).indicator
      (fun ω => S.p r * (S.A0 n ω u' - S.A0 n ω u)) ω) _
      (fun r _ => ((hΔint.const_mul (S.p r)).indicator (hE r)).integrableOn),
    integral_finsetSum (f := fun r ω => (E r).indicator
      (fun _ => S.p r * ((S.lam0 n : ℝ) * ((u' : ℝ) - u))) ω) _
      (fun r _ => ((integrable_const _).indicator (hE r)).integrableOn)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [setIntegral_indicator (hE r), setIntegral_indicator (hE r), integral_const_mul,
    integral_const_mul, lemma_4_3_poisson_martingale S n huu (hBu.inter (hEh r)),
    setIntegral_const, smul_eq_mul]
  ring

end Aux_RankBasedSDI_l43c

open Aux_RankBasedSDI_l43c RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) {s t : ℝ≥0} (hst : s ≤ t)
    {B : Set Ω} (hB : MeasurableSet[historySigma S n s] B) :
    ∫ ω in B, (S.A n i ω t - S.A n i ω s) ∂S.P =
      ∫ ω in B, (S.lam0 n : ℝ) * (∫ v in (s : ℝ)..(t : ℝ),
        S.p (rank (fun j => S.X n j ω v) i)) ∂S.P := by
  have := S.isProbability
  rcases eq_or_lt_of_le hst with heq | hlt
  · subst heq; simp
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hstR : (s : ℝ) < t := NNReal.coe_lt_coe.2 hlt
  have hg0 : ∀ m j, 0 ≤ gridR s t m j := fun m j => hs0.trans (grid_ge hstR.le m j)
  set G : Ω → ℝ → ℝ := fun ω v => S.p (rank (fun j => S.X n j ω v) i) with hGd
  have hGm : ∀ v, Measurable (fun ω => G ω v) := fun v =>
    (measurable_of_countable S.p).comp ((meas_rank i).comp
      (measurable_pi_lambda _ fun j => S.X_measurable n j v))
  have hGb : ∀ ω v, ‖G ω v‖ ≤ 1 := fun ω v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]; exact p_le_one S _
  have hTerm : ∀ m j, Integrable (fun ω => G ω (gridR s t m j) *
      (S.A0 n ω (gridR s t m (j + 1)) - S.A0 n ω (gridR s t m j))) S.P := fun m j =>
    ((A0_int S n (hg0 m (j + 1))).sub (A0_int S n (hg0 m j))).bdd_mul
      (hGm _).aestronglyMeasurable (Eventually.of_forall fun ω => hGb ω _)
  have hTerm2 : ∀ m j, Integrable (fun ω => G ω (gridR s t m j) *
      ((S.lam0 n : ℝ) * (gridR s t m (j + 1) - gridR s t m j))) S.P := fun m j =>
    (integrable_const _).bdd_mul (hGm _).aestronglyMeasurable
      (Eventually.of_forall fun ω => hGb ω _)
  set Sig : ℕ → Ω → ℝ := fun m ω => ∑ j ∈ Finset.range (m + 1), G ω (gridR s t m j) *
      (S.A0 n ω (gridR s t m (j + 1)) - S.A0 n ω (gridR s t m j)) with hSig
  set Rie : ℕ → Ω → ℝ := fun m ω => (S.lam0 n : ℝ) *
      ∑ j ∈ Finset.range (m + 1), G ω (gridR s t m j) * (((t : ℝ) - s) / (m + 1)) with hRie
  have hP1 : ∀ m, ∫ ω in B, Sig m ω ∂S.P = ∫ ω in B, Rie m ω ∂S.P := by
    intro m
    have hR : ∀ ω, Rie m ω = ∑ j ∈ Finset.range (m + 1), G ω (gridR s t m j) *
        ((S.lam0 n : ℝ) * (gridR s t m (j + 1) - gridR s t m j)) := by
      intro ω
      simp only [hRie, grid_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hSig, integral_finsetSum _ (fun j _ => (hTerm m j).integrableOn)]
    simp_rw [hR]
    rw [integral_finsetSum _ (fun j _ => (hTerm2 m j).integrableOn)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact piece S n i (u := ⟨gridR s t m j, hg0 m j⟩) (u' := ⟨gridR s t m (j + 1), hg0 m (j + 1)⟩)
      (NNReal.coe_le_coe.1 (grid_ge hstR.le m j))
      (NNReal.coe_le_coe.1 (grid_mono hstR.le m (Nat.le_succ j))) hB
  have hF : ∀ y : Fin N → ℝ, |S.p (rank y i)| ≤ 1 := fun y => by
    rw [abs_of_nonneg (S.p_nonneg _)]; exact p_le_one S _
  have hdet : ∀ᵐ ω ∂S.P, CountPath (S.A0 n ω) := countPath_ae (S.A0_poisson n)
  have hlim1 := tendsto_integral_of_dominated_convergence (μ := S.P.restrict B) (F := Sig)
    (bound := fun ω => S.A0 n ω t - S.A0 n ω s)
    (fun m => (integrable_finsetSum _ fun j _ => hTerm m j).integrableOn.aestronglyMeasurable)
    ((A0_int S n t.2).sub (A0_int S n s.2)).integrableOn
    (fun m => Eventually.of_forall fun ω => by
      have hmono := (S.A0_poisson n).2.2.1 ω
      have hΔ : ∀ j, 0 ≤ S.A0 n ω (gridR s t m (j + 1)) - S.A0 n ω (gridR s t m j) := fun j =>
        sub_nonneg.2 (hmono (Set.mem_Ici.2 (hg0 m j)) (Set.mem_Ici.2 (hg0 m (j + 1)))
          (grid_mono hstR.le m (Nat.le_succ j)))
      calc ‖Sig m ω‖ ≤ ∑ j ∈ Finset.range (m + 1), ‖G ω (gridR s t m j) *
            (S.A0 n ω (gridR s t m (j + 1)) - S.A0 n ω (gridR s t m j))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (m + 1),
            (S.A0 n ω (gridR s t m (j + 1)) - S.A0 n ω (gridR s t m j)) :=
          Finset.sum_le_sum fun j _ => by
            rw [norm_mul, Real.norm_of_nonneg (hΔ j)]
            exact mul_le_of_le_one_left (hΔ j) (hGb ω _)
        _ = S.A0 n ω t - S.A0 n ω s := by
          rw [Finset.sum_range_sub (fun j => S.A0 n ω (gridR s t m j)), grid_last, grid_zero])
    (ae_restrict_of_ae (hdet.mono fun ω hω =>
      (det_limits hω (fun j => S.X n j ω) (fun j => S.X_cadlag n j ω)
        (fun j w hw => S.X_nat n j ω w hw) (fun y => S.p (rank y i)) hF hs0 hstR).1))
  have hlim2 := tendsto_integral_of_dominated_convergence (μ := S.P.restrict B) (F := Rie)
    (bound := fun _ => (S.lam0 n : ℝ) * ((t : ℝ) - s))
    (fun m => ((Finset.measurable_sum _ fun j _ => (hGm _).mul_const _).const_mul
      _).aestronglyMeasurable)
    (integrable_const _)
    (fun m => Eventually.of_forall fun ω => by
      have hl0 : (0 : ℝ) ≤ S.lam0 n := (S.lam0 n).2
      have hΔ0 : (0 : ℝ) ≤ ((t : ℝ) - s) / (m + 1) := (delta_pos hstR m).le
      have h1 : ‖∑ j ∈ Finset.range (m + 1), G ω (gridR s t m j) * (((t : ℝ) - s) / (m + 1))‖
          ≤ ∑ j ∈ Finset.range (m + 1), (((t : ℝ) - s) / (m + 1)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Real.norm_of_nonneg hΔ0]
          exact mul_le_of_le_one_left hΔ0 (hGb ω _))
      have h2 : ∑ j ∈ Finset.range (m + 1), (((t : ℝ) - s) / (m + 1)) = (t : ℝ) - s := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp
      rw [h2] at h1
      simp only [hRie]
      rw [norm_mul, Real.norm_of_nonneg hl0]
      exact mul_le_mul_of_nonneg_left h1 hl0)
    (ae_restrict_of_ae (hdet.mono fun ω hω =>
      ((det_limits hω (fun j => S.X n j ω) (fun j => S.X_cadlag n j ω)
        (fun j w hw => S.X_nat n j ω w hw) (fun y => S.p (rank y i)) hF hs0 hstR).2).const_mul
          (S.lam0 n : ℝ)))
  rw [lemma_4_3_routing_compensator S n i hst hB]
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun m => (hP1 m).symm)
