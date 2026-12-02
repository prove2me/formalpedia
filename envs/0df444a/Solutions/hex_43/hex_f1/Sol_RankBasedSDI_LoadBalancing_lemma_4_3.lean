-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:04:18.179705+00:00
-- url     : https://prove2.me/submissions/7ab65105-2994-48da-9066-f3919c1f8053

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
import Theorems.hex_7f.hex_1b.Thm_RankBasedSDI_LoadBalancing_lemma_4_3_martingale
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_l43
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

theorem left_value {a : ℝ → ℝ} (h : CountPath a) {s : ℝ} (hs : 0 < s) :
    ∃ v, 0 ≤ v ∧ v < s ∧ (∀ w ∈ Set.Ico v s, a w = a v) ∧ a v ≤ a s ∧ a s ≤ a v + 1 := by
  obtain ⟨ks, hks⟩ := h.nat s hs.le
  set V : Set ℕ := {k | ∃ w, 0 ≤ w ∧ w < s ∧ a w = k} with hV
  have hV0 : (0 : ℕ) ∈ V := ⟨0, le_rfl, hs, by simp [h.zero]⟩
  have hVb : BddAbove V := by
    refine ⟨ks, fun k hk => ?_⟩
    obtain ⟨w, hw0, hws, hwk⟩ := hk
    have := h.mono (Set.mem_Ici.2 hw0) (Set.mem_Ici.2 hs.le) hws.le
    rw [hwk, hks] at this
    exact_mod_cast this
  obtain ⟨w0, hw00, hw0s, hw0k⟩ := Nat.sSup_mem ⟨0, hV0⟩ hVb
  obtain ⟨v1, hv10, hv1s, hv1⟩ := h.unit s hs
  set v := max v1 w0 with hvdef
  have hv0 : 0 ≤ v := le_max_of_le_left hv10
  have hvs : v < s := max_lt hv1s hw0s
  have hle : ∀ w, 0 ≤ w → w < s → a w ≤ sSup V := by
    intro w hw0 hws
    obtain ⟨kw, hkw⟩ := h.nat w hw0
    rw [hkw]
    exact_mod_cast le_csSup hVb ⟨w, hw0, hws, hkw⟩
  have hav : a v = sSup V := by
    refine le_antisymm (hle v hv0 hvs) ?_
    rw [← hw0k]
    exact h.mono (Set.mem_Ici.2 hw00) (Set.mem_Ici.2 hv0) (le_max_right _ _)
  refine ⟨v, hv0, hvs, fun w hw => ?_, h.mono (Set.mem_Ici.2 hv0) (Set.mem_Ici.2 hs.le) hvs.le,
    hv1 v ⟨le_max_left _ _, hvs⟩⟩
  have hw0 : 0 ≤ w := hv0.trans hw.1
  refine le_antisymm ?_ (h.mono (Set.mem_Ici.2 hv0) (Set.mem_Ici.2 hw0) hw.1)
  rw [hav]
  exact hle w hw0 hw.2

/-- The `k`-th jump time. -/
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

theorem jump_eq_tau {a : ℝ → ℝ} (h : CountPath a) {s : ℝ} (hs : 0 < s) {v : ℝ} (hv0 : 0 ≤ v)
    (hvs : v < s) (hconst : ∀ w ∈ Set.Ico v s, a w = a v) (hne : a s ≠ a v) (hle : a v ≤ a s)
    (hle1 : a s ≤ a v + 1) {ks : ℕ} (hks : a s = ks) :
    1 ≤ ks ∧ tau a ks = s := by
  obtain ⟨kv, hkv⟩ := h.nat v hv0
  have hks' : a s = a v + 1 := by
    rw [hks, hkv] at hle hle1 hne ⊢
    have h1 : kv ≤ ks := by exact_mod_cast hle
    have h2 : ks ≤ kv + 1 := by exact_mod_cast hle1
    have h3 : ks ≠ kv := fun e => hne (by rw [e])
    have : ks = kv + 1 := by omega
    rw [this]; push_cast; ring
  have hk1 : 1 ≤ ks := by
    have : (ks : ℝ) = kv + 1 := by rw [← hks, hks', hkv]
    have : ks = kv + 1 := by exact_mod_cast this
    omega
  refine ⟨hk1, ?_⟩
  obtain ⟨hτpos, hτs, hτk, -⟩ := tau_spec h hs.le hk1 (le_of_eq hks.symm)
  refine le_antisymm hτs ?_
  by_contra hc
  push Not at hc
  set w := max (tau a ks) v with hw
  have hwI : w ∈ Set.Ico v s := ⟨le_max_right _ _, max_lt hc hvs⟩
  have h1 := hconst w hwI
  have h2 := h.mono (Set.mem_Ici.2 hτpos.le) (Set.mem_Ici.2 (hv0.trans (le_max_right _ _)))
    (le_max_left (tau a ks) v)
  rw [hτk, h1, ← hks, hks'] at h2
  linarith


theorem left_lim_f {a : ℝ → ℝ} (G : ℕ → ℝ) (I : ℝ → ℝ) (hI : ContinuousOn I (Set.Ici 0))
    {q : ℝ} (f : ℝ → ℝ) (hf : ∀ w, 0 ≤ w → f w = (G ⌊a w⌋₊ - I w) / q) {s v : ℝ} (hs : 0 < s)
    (hv0 : 0 ≤ v) (hvs : v < s) (hconst : ∀ w ∈ Set.Ico v s, a w = a v) :
    Function.leftLim f s = (G ⌊a v⌋₊ - I s) / q := by
  have hIc : ContinuousAt I s := hI.continuousAt (Ici_mem_nhds hs)
  have hT : Tendsto (fun w => (G ⌊a v⌋₊ - I w) / q) (𝓝[<] s) (𝓝 ((G ⌊a v⌋₊ - I s) / q)) :=
    ((tendsto_const_nhds.sub (hIc.tendsto.mono_left nhdsWithin_le_nhds)).div_const q)
  refine leftLim_eq_of_tendsto (hT.congr' ?_)
  filter_upwards [Ico_mem_nhdsLT hvs] with w hw
  rw [hf w (hv0.trans hw.1), hconst w hw]

theorem qv_det {a : ℝ → ℝ} (h : CountPath a) (c : ℕ → ℝ) (hc : ∀ k, c k = 0 ∨ c k = 1)
    (I : ℝ → ℝ) (hI : ContinuousOn I (Set.Ici 0)) {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ)
    (hf : ∀ w, 0 ≤ w → f w = ((∑ k ∈ Finset.Icc 1 ⌊a w⌋₊, c k) - I w) / q) {t : ℝ}
    (ht : 0 ≤ t) :
    sqJumpSum f t = ENNReal.ofReal ((∑ k ∈ Finset.Icc 1 ⌊a t⌋₊, c k) / q ^ 2) := by
  classical
  set G : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, c k with hG
  have hG1 : ∀ m : ℕ, G (m + 1) - G m = c (m + 1) := by
    intro m
    simp only [hG]
    rw [Finset.sum_Icc_succ_top (by omega)]
    ring
  set g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ((f s - Function.leftLim f s) ^ 2) with hg
  obtain ⟨K, hK⟩ := h.nat t ht
  have hKf : ⌊a t⌋₊ = K := by rw [hK, Nat.floor_natCast]
  -- value of the summand at a point of `(0, t]`
  have hflat : ∀ s, 0 < s → ∀ v, 0 ≤ v → v < s → (∀ w ∈ Set.Ico v s, a w = a v) →
      a s = a v → g s = 0 := by
    intro s hs v hv0 hvs hconst hne
    have hL := left_lim_f G I hI f hf hs hv0 hvs hconst
    simp only [hg, hf s hs.le, hL, hne, hG, sub_self]
    norm_num
  have hjump : ∀ s, 0 < s → ∀ v, 0 ≤ v → v < s → (∀ w ∈ Set.Ico v s, a w = a v) →
      a v ≤ a s → a s ≤ a v + 1 → ∀ ks : ℕ, a s = ks → a s ≠ a v →
      g s = ENNReal.ofReal (c ks / q ^ 2) := by
    intro s hs v hv0 hvs hconst hle hle1 ks hks hne
    have hL := left_lim_f G I hI f hf hs hv0 hvs hconst
    obtain ⟨kv, hkv⟩ := h.nat v hv0
    have e : ks = kv + 1 := by
      rw [hks, hkv] at hle hle1 hne
      have h1 : kv ≤ ks := by exact_mod_cast hle
      have h2 : ks ≤ kv + 1 := by exact_mod_cast hle1
      have h3 : ks ≠ kv := fun e => hne (by rw [e])
      omega
    have hfs := hf s hs.le
    simp only [hg, hfs, hL, hks, hkv, Nat.floor_natCast]
    rw [e]
    have : (G (kv + 1) - I s) / q - (G kv - I s) / q = c (kv + 1) / q := by
      rw [← hG1 kv]; ring
    rw [this, div_pow]
    congr 1
    rcases hc (kv + 1) with h0 | h0 <;> rw [h0] <;> norm_num
  have hval : ∀ s, 0 < s → s ≤ t →
      (∃ ks : ℕ, a s = ks ∧ 1 ≤ ks ∧ tau a ks = s) ∨ g s = 0 := by
    intro s hs hst
    obtain ⟨v, hv0, hvs, hconst, hle, hle1⟩ := left_value h hs
    obtain ⟨ks, hks⟩ := h.nat s hs.le
    by_cases hne : a s = a v
    · exact Or.inr (hflat s hs v hv0 hvs hconst hne)
    · obtain ⟨hk1, hτ⟩ := jump_eq_tau h hs hv0 hvs hconst hne hle hle1 hks
      exact Or.inl ⟨ks, hks, hk1, hτ⟩
  -- reduce to a finite sum over the jump times
  unfold sqJumpSum
  change ∑' s : Set.Ioc (0 : ℝ) t, g s = _
  rw [tsum_subtype (Set.Ioc (0 : ℝ) t) g,
    tsum_eq_sum (s := (Finset.Icc 1 K).image (tau a)) (fun b hb => ?_)]
  · rw [Finset.sum_image (fun k hk k' hk' e => ?_)]
    · have hterm : ∀ k ∈ Finset.Icc 1 K,
          (Set.Ioc (0 : ℝ) t).indicator g (tau a k) = ENNReal.ofReal (c k / q ^ 2) := by
        intro k hk
        obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.1 hk
        have hkt : (k : ℝ) ≤ a t := by rw [hK]; exact_mod_cast hkK
        obtain ⟨hτ0, hτt, hτk, -⟩ := tau_spec h ht hk1 hkt
        rw [Set.indicator_of_mem (show tau a k ∈ Set.Ioc (0 : ℝ) t from ⟨hτ0, hτt⟩)]
        obtain ⟨v, hv0, hvs, hconst, hle, hle1⟩ := left_value h hτ0
        obtain ⟨-, -, -, hbelow⟩ := tau_spec h ht hk1 hkt
        have hb := hbelow v hv0 hvs
        refine hjump _ hτ0 v hv0 hvs hconst hle hle1 k hτk ?_
        rw [hτk]
        intro e
        linarith
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => by
        rcases hc k with h0 | h0 <;> rw [h0] <;> positivity), hKf, Finset.sum_div]
    · obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.1 hk
      obtain ⟨hk1', hkK'⟩ := Finset.mem_Icc.1 hk'
      have hτk := (tau_spec h ht hk1 (by rw [hK]; exact_mod_cast hkK)).2.2.1
      have hτk' := (tau_spec h ht hk1' (by rw [hK]; exact_mod_cast hkK')).2.2.1
      have : (k : ℝ) = k' := by rw [← hτk, ← hτk']; exact congrArg a e
      exact_mod_cast this
  · by_cases hbI : b ∈ Set.Ioc (0 : ℝ) t
    · rw [Set.indicator_of_mem hbI]
      rcases hval b hbI.1 hbI.2 with ⟨ks, hks, hk1, hτ⟩ | h0
      · exfalso
        apply hb
        refine Finset.mem_image.2 ⟨ks, Finset.mem_Icc.2 ⟨hk1, ?_⟩, hτ⟩
        have := h.mono (Set.mem_Ici.2 hbI.1.le) (Set.mem_Ici.2 ht) hbI.2
        rw [hks, hK] at this
        exact_mod_cast this
      · exact h0
    · exact Set.indicator_of_notMem hbI g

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

/-- The history filtration `Fⁿ_t`. -/
noncomputable def histF {Ω : Type*} [mΩ : MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) : Filtration ℝ≥0 mΩ where
  seq := historySigma S n
  mono' := fun _ _ h => hist_mono S n h
  le' := hist_le S n

theorem compensator_cont {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) (ω : Ω) (lam : ℝ) :
    ContinuousOn (fun w => lam * ∫ x in (0 : ℝ)..w, S.p (rank (fun j => S.X n j ω x) i))
      (Set.Ici 0) := by
  refine continuousOn_const.mul ?_
  refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with hxy | hxy
  · obtain ⟨b1, b2⟩ := incr_I S n i ω (Set.mem_Ici.1 hx) hxy
    rw [abs_sub_comm, abs_of_nonneg b1, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact b2
  · obtain ⟨b1, b2⟩ := incr_I S n i ω (Set.mem_Ici.1 hy) hxy
    rw [abs_of_nonneg b1, abs_of_nonneg (by linarith)]
    exact b2

end Aux_RankBasedSDI_l43

open Aux_RankBasedSDI_l43 RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) :
    ∃ F : Filtration ℝ≥0 mΩ, (∀ t, F t = historySigma S n t) ∧
      (∀ t : ℝ≥0, Integrable (fun ω => Mhat S n ω t i) S.P) ∧
      Martingale (fun (t : ℝ≥0) ω => Mhat S n ω t i) F S.P ∧
      ∀ᵐ ω ∂S.P, ∀ t : ℝ, 0 ≤ t →
        sqJumpSum (fun s => Mhat S n ω s i) t = ENNReal.ofReal ((n : ℝ)⁻¹ * S.A n i ω t) := by
  have hM := lemma_4_3_martingale S n i (histF S n) (fun t => rfl)
  refine ⟨histF S n, fun t => rfl, fun t => hM.integrable t, hM, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Eventually.of_forall fun ω t _ => ?_
    have h0 : (fun s => Mhat S 0 ω s i) = fun _ => 0 := by
      funext s; simp [Mhat, Ahat, Phat]
    rw [h0]
    simp only [sqJumpSum]
    have hz : ∀ a : ℝ, Function.leftLim (fun _ : ℝ => (0 : ℝ)) a = 0 := fun a =>
      leftLim_eq_of_tendsto tendsto_const_nhds
    simp [hz]
  filter_upwards [S.routing n i, countPath_ae (S.A0_poisson n)] with ω hr hcp t ht
  have hsq : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set c : ℕ → ℝ := fun k =>
    if rank (fun j => Function.leftLim (S.X n j ω) (arrivalEpoch (S.A0 n ω) k)) i = S.θ n k ω
    then 1 else 0 with hc
  have hc01 : ∀ k, c k = 0 ∨ c k = 1 := fun k => by
    simp only [hc]; split_ifs <;> simp
  set I : ℝ → ℝ := fun w => (S.lam0 n : ℝ) * ∫ x in (0 : ℝ)..w,
    S.p (rank (fun j => S.X n j ω x) i) with hI
  have hIc : ContinuousOn I (Set.Ici 0) := compensator_cont S n i ω _
  have hf : ∀ w, 0 ≤ w → Mhat S n ω w i =
      ((∑ k ∈ Finset.Icc 1 ⌊S.A0 n ω w⌋₊, c k) - I w) / Real.sqrt n := by
    intro w hw
    simp only [Mhat, Ahat, Phat, hr w hw, routedCount, hI, hc]
    field_simp
  rw [qv_det hcp c hc01 I hIc hsq (fun s => Mhat S n ω s i) hf ht, hr t ht, Real.sq_sqrt
    (by positivity)]
  simp only [routedCount, hc]
  congr 1
  rw [div_eq_inv_mul]
