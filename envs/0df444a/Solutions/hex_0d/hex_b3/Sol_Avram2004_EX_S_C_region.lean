-- Prove2me | solution 1 for Avram2004.EX.S_C_region
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:16.583134+00:00
-- url     : https://prove2.me/submissions/6f41ba5e-eb5a-4fab-b575-fcc810a72cdd

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
import Theorems.hex_b5.hex_f6.Thm_Avram2004_EX_S_Tminus_isStoppingTime
import Theorems.hex_24.hex_82.Thm_Avram2004_EX_S_W_diff
import Theorems.hex_df.hex_b8.Thm_Avram2004_EX_S_W_mono
import Theorems.hex_5d.hex_5d.Thm_Avram2004_EX_S_W_pos
import Theorems.hex_24.hex_67.Thm_Avram2004_EX_S_two_sided_down
import Theorems.hex_3a.hex_4a.Thm_Avram2004_EX_S_two_sided_up
import Theorems.hex_e4.hex_ac.Thm_Avram2004_EX_S_up_laplace

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.CSAND

open Avram2004.Markov92562e40 Avram2004.Canadized

noncomputable def hitG (F : ℝ≥0 → ℝ) (k : ℝ) : WithTop ℝ≥0 :=
  ⨅ t ∈ {t | k ≤ F t}, (t : WithTop ℝ≥0)

noncomputable def hitS (F : ℝ≥0 → ℝ) (c : ℝ) : WithTop ℝ≥0 :=
  ⨅ t ∈ {t | c < F t}, (t : WithTop ℝ≥0)

lemma wt_eq_of_iff {x y : WithTop ℝ≥0} (h : ∀ s : ℝ≥0, x ≤ s ↔ y ≤ s) : x = y := by
  cases x with
  | top =>
    cases y with
    | top => rfl
    | coe b => exact absurd ((h b).2 le_rfl) (not_le.2 (WithTop.coe_lt_top b))
  | coe a =>
    cases y with
    | top => exact absurd ((h a).1 le_rfl) (not_le.2 (WithTop.coe_lt_top a))
    | coe b =>
      exact le_antisymm ((h b).2 le_rfl) ((h a).1 le_rfl)

lemma wt_le_of_imp {x y : WithTop ℝ≥0} (h : ∀ s : ℝ≥0, y ≤ s → x ≤ s) : x ≤ y := by
  cases y with
  | top => exact le_top
  | coe b => exact h b le_rfl

lemma hitG_le_of {F : ℝ≥0 → ℝ} {k : ℝ} {r : ℝ≥0} (h : k ≤ F r) : hitG F k ≤ r :=
  iInf₂_le r h

lemma hitG_le_iff {F : ℝ≥0 → ℝ} (hr : ∀ s, ContinuousWithinAt F (Ici s) s) (k : ℝ) (s : ℝ≥0) :
    hitG F k ≤ s ↔ ∃ r ≤ s, k ≤ F r := by
  constructor
  · intro h
    by_cases hne : {t | k ≤ F t}.Nonempty
    · set s0 := sInf {t | k ≤ F t}
      have hs0 : k ≤ F s0 := AV1.sInf_mem_level F hr k hne
      have h2 : ((s0 : ℝ≥0) : WithTop ℝ≥0) ≤ hitG F k :=
        le_iInf₂ fun u hu => WithTop.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hu)
      exact ⟨s0, WithTop.coe_le_coe.1 (h2.trans h), hs0⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      unfold hitG at h
      rw [hne] at h
      simp only [Set.mem_empty_iff_false, iInf_false, iInf_top, top_le_iff,
        WithTop.coe_ne_top] at h
  · rintro ⟨r, hrs, hr⟩
    exact (hitG_le_of hr).trans (WithTop.coe_le_coe.2 hrs)

lemma lt_hitG_iff {F : ℝ≥0 → ℝ} (hr : ∀ s, ContinuousWithinAt F (Ici s) s) (k : ℝ) (s : ℝ≥0) :
    (s : WithTop ℝ≥0) < hitG F k ↔ ∀ r ≤ s, F r < k := by
  rw [← not_le, hitG_le_iff hr]
  simp only [not_exists, not_and, not_le]

lemma hitG_eq_coe {F : ℝ≥0 → ℝ} (hr : ∀ s, ContinuousWithinAt F (Ici s) s) {k : ℝ} {t : ℝ≥0}
    (h : hitG F k = t) : k ≤ F t ∧ ∀ r < t, F r < k := by
  have hlt : ∀ r < t, F r < k := by
    intro r hrt
    by_contra hc
    have := hitG_le_of (not_lt.1 hc)
    rw [h] at this
    exact absurd (WithTop.coe_le_coe.1 this) (not_le.2 hrt)
  obtain ⟨r, hrt, hkr⟩ := (hitG_le_iff hr k t).1 h.le
  rcases eq_or_lt_of_le hrt with h' | h'
  · exact ⟨h' ▸ hkr, hlt⟩
  · exact absurd (hlt r h') (not_lt.2 hkr)

lemma hitS_le_of {F : ℝ≥0 → ℝ} {c : ℝ} {r : ℝ≥0} (h : c < F r) : hitS F c ≤ r :=
  iInf₂_le r h

lemma le_of_lt_hitS {F : ℝ≥0 → ℝ} {c : ℝ} {s : ℝ≥0} (h : (s : WithTop ℝ≥0) < hitS F c) :
    ∀ r ≤ s, F r ≤ c := by
  intro r hrs
  by_contra hc
  have := (hitS_le_of (not_le.1 hc)).trans (WithTop.coe_le_coe.2 hrs)
  exact absurd h (not_lt.2 this)

lemma hitS_eq_coe {F : ℝ≥0 → ℝ} (hr : ∀ s, ContinuousWithinAt F (Ici s) s) {c : ℝ} {t : ℝ≥0}
    (h : hitS F c = t) : (∀ r < t, F r ≤ c) ∧ c ≤ F t := by
  have hlt : ∀ r < t, F r ≤ c := fun r hrt =>
    le_of_lt_hitS (by rw [h]; exact WithTop.coe_lt_coe.2 hrt) r le_rfl
  refine ⟨hlt, ?_⟩
  by_contra hc
  push Not at hc
  have hev : ∀ᶠ r in 𝓝[≥] t, F r < c := (hr t).eventually (gt_mem_nhds hc)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  have : ((u : ℝ≥0) : WithTop ℝ≥0) ≤ hitS F c := by
    refine le_iInf₂ fun r hr' => WithTop.coe_le_coe.2 ?_
    by_contra hru
    push Not at hru
    have hr'' : c < F r := hr'
    rcases lt_or_ge r t with hrt | hrt
    · exact absurd (hlt r hrt) (not_le.2 hr'')
    · exact absurd (hsub ⟨hrt, hru⟩) (not_lt.2 hr''.le)
  rw [h] at this
  exact absurd (WithTop.coe_le_coe.1 this) (not_le.2 hu)

lemma hitS_lt_iff (F : ℝ≥0 → ℝ) (c : ℝ) (i : ℝ≥0) :
    hitS F c < i ↔ ∃ t, t < i ∧ c < F t := by
  constructor
  · intro h
    unfold hitS at h
    simp only [iInf_lt_iff] at h
    obtain ⟨t, ht, hti⟩ := h
    exact ⟨t, WithTop.coe_lt_coe.1 hti, ht⟩
  · rintro ⟨t, hti, ht⟩
    exact (hitS_le_of ht).trans_lt (WithTop.coe_lt_coe.2 hti)

lemma supI_le (f : ℝ≥0 → ℝ) (t : ℝ≥0) {M : ℝ} (h : ∀ r ≤ t, f r ≤ M) :
    sSup (f '' Icc 0 t) ≤ M :=
  csSup_le (PathCR.supIcc_nonempty f t) (by rintro _ ⟨r, hr, rfl⟩; exact h r hr.2)

structure Good (w : ℝ≥0 → ℝ) : Prop where
  zero : w 0 = 0
  rc : ∀ t, ContinuousWithinAt w (Ici t) t
  ll : ∀ t : ℝ≥0, 0 < t → ∃ l, Tendsto w (𝓝[<] t) (𝓝 l)
  npj : ∀ t : ℝ≥0, 0 < t → w t ≤ Function.leftLim w t

noncomputable def Rp (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := max 0 (sSup (w '' Icc 0 t)) - w t

lemma Rp_nonneg {w : ℝ≥0 → ℝ} (hw : Good w) (t : ℝ≥0) : 0 ≤ Rp w t := by
  unfold Rp
  have h1 := PathCR.le_supIcc w hw.rc hw.ll (le_refl t)
  have h2 := le_max_right 0 (sSup (w '' Icc 0 t))
  linarith

lemma Rp_rc {w : ℝ≥0 → ℝ} (hw : Good w) (t : ℝ≥0) : ContinuousWithinAt (Rp w) (Ici t) t :=
  (continuousWithinAt_const.max (PathCR.supIcc_rightCont w hw.rc hw.ll t)).sub (hw.rc t)

lemma Rp_lusc {w : ℝ≥0 → ℝ} (hw : Good w) (s : ℝ≥0) (hs : 0 < s) (c : ℝ) (hc : Rp w s < c) :
    ∀ᶠ u in 𝓝[<] s, Rp w u < c := by
  obtain ⟨l, hl⟩ := hw.ll s hs
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hjump : w s ≤ l := by
    have := hw.npj s hs
    rwa [leftLim_eq_of_tendsto hl] at this
  have hM : ∀ u ≤ s, max 0 (sSup (w '' Icc 0 u)) ≤ max 0 (sSup (w '' Icc 0 s)) := fun u hu =>
    max_le_max_left 0 (PathCR.supIcc_mono _ hw.rc hw.ll hu)
  have hlim : Tendsto (fun u => max 0 (sSup (w '' Icc 0 s)) - w u) (𝓝[<] s)
      (𝓝 (max 0 (sSup (w '' Icc 0 s)) - l)) := tendsto_const_nhds.sub hl
  have hlt : max 0 (sSup (w '' Icc 0 s)) - l < c := by
    unfold Rp at hc
    linarith
  filter_upwards [hlim.eventually_lt_const hlt, self_mem_nhdsWithin] with u hu hus
  unfold Rp
  have := hM u (le_of_lt hus)
  linarith

lemma Rp_eq_reflQ {w : ℝ≥0 → ℝ} (hw : Good w) (q : ℝ≥0) : Rp w q = reflQ q (0, w) := by
  rw [reflQ_eq q 0 w hw.rc (bddAbove_of_cadlag w hw.rc hw.ll q)]
  have hI : Set.Icc (0 : ℝ≥0) q = Set.Iic q := by
    ext u; simp only [Set.mem_Icc, Set.mem_Iic, zero_le, true_and]
  unfold Rp
  rw [hI]

def Cev (k : ℝ) (t : ℝ≥0) : Set (ℝ≥0 → ℝ) :=
  ⋂ j : ℕ, ⋃ q ∈ AV1.Dq t, {w | k - 1 / ((j : ℝ) + 1) < reflQ q (0, w)}

lemma measurableSet_Cev (k : ℝ) (t : ℝ≥0) : MeasurableSet (Cev k t) := by
  refine MeasurableSet.iInter fun j => MeasurableSet.biUnion (AV1.Dq_countable t) fun q _ => ?_
  exact measurableSet_lt measurable_const
    ((measurable_reflQ q).comp (measurable_const.prodMk measurable_id))

lemma mem_Cev_iff {w : ℝ≥0 → ℝ} (hw : Good w) (k : ℝ) (t : ℝ≥0) :
    w ∈ Cev k t ↔ hitG (Rp w) k ≤ t := by
  rw [hitG_le_iff (Rp_rc hw) k t]
  simp only [Cev, Set.mem_iInter, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  constructor
  · intro h
    by_contra hτ
    push Not at hτ
    have hall : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, Rp w s < k := fun s hs => hτ s hs.2
    obtain ⟨ε, hε, hgap⟩ := AV1.uniform_gap _ (Rp_rc hw)
      (fun s hs c hc => Rp_lusc hw s hs c hc) k isCompact_Icc hall
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, hq, hkq⟩ := h j
    have := hgap q (AV1.Dq_sub t hq)
    rw [Rp_eq_reflQ hw] at this
    have hj' : 1 / ((j : ℝ) + 1) < ε := hj
    linarith
  · rintro ⟨s, hst, hsS⟩ j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    rcases eq_or_lt_of_le hst with hst | hst
    · exact ⟨t, Or.inl rfl, by rw [← Rp_eq_reflQ hw, ← hst]; linarith⟩
    · obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (Rp_rc hw s) _ hj
      obtain ⟨r, hrD, hsr, hrδ⟩ := AV1.exists_Dq_near t s hst δ hδ
      refine ⟨r, hrD, ?_⟩
      rw [← Rp_eq_reflQ hw]
      have hd : dist r s < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsr.le))]
        linarith
      have := hδ' (show r ∈ Set.Ici s from hsr.le) hd
      rw [Real.dist_eq, abs_lt] at this
      linarith

def Hset (k : ℝ) (n j : ℕ) : Set (ℝ≥0 → ℝ) :=
  Cev k (AV2.grid n j) ∩ ⋂ i ∈ Finset.range j, (Cev k (AV2.grid n i))ᶜ

lemma measurableSet_Hset (k : ℝ) (n j : ℕ) : MeasurableSet (Hset k n j) :=
  (measurableSet_Cev k _).inter (MeasurableSet.biInter (Finset.range j).countable_toSet
    fun i _ => (measurableSet_Cev k _).compl)

noncomputable def phiN (k u v : ℝ) (n : ℕ) (w : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, (Hset k n j).indicator (fun w => ENNReal.ofReal
    (Real.exp (-u * (AV2.grid n j : ℝ) - v * reflQ (AV2.grid n j) (0, w)))) w

noncomputable def PhiF (k u v : ℝ) (w : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  liminf (fun n => phiN k u v n w) atTop

lemma measurable_PhiF (k u v : ℝ) : Measurable (PhiF k u v) := by
  refine Measurable.liminf fun n => Measurable.ennreal_tsum fun j => ?_
  refine Measurable.indicator ?_ (measurableSet_Hset k n j)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.sub (measurable_const.mul
      ((measurable_reflQ _).comp (measurable_const.prodMk measurable_id)))))

noncomputable def Fp (k u v : ℝ) (w : ℝ≥0 → ℝ) : ℝ :=
  match hitG (Rp w) k with
  | none => 0
  | some t => Real.exp (-u * (t : ℝ) - v * Rp w t)

lemma mem_Hset_iff {w : ℝ≥0 → ℝ} (hw : Good w) (k : ℝ) (n j : ℕ) (t : ℝ≥0)
    (ht : hitG (Rp w) k = t) : w ∈ Hset k n j ↔ j = ⌈t * 2 ^ n⌉₊ := by
  have key : ∀ i : ℕ, w ∈ Cev k (AV2.grid n i) ↔ ⌈t * 2 ^ n⌉₊ ≤ i := by
    intro i
    rw [mem_Cev_iff hw, ht, WithTop.coe_le_coe, Nat.ceil_le, AV2.grid,
      le_div_iff₀ (by positivity)]
  simp only [Hset, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, key]
  constructor
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with h | h
    · exact h.symm
    · exact absurd le_rfl (h2 _ h)
  · rintro rfl
    exact ⟨le_rfl, fun i hi hle => absurd (lt_of_lt_of_le hi hle) (lt_irrefl _)⟩

lemma PhiF_eq {w : ℝ≥0 → ℝ} (hw : Good w) (k u v : ℝ) :
    PhiF k u v w = ENNReal.ofReal (Fp k u v w) := by
  unfold PhiF Fp
  cases ht : hitG (Rp w) k with
  | top =>
    have h0 : ∀ n, phiN k u v n w = 0 := by
      intro n
      unfold phiN
      refine ENNReal.tsum_eq_zero.2 fun j => Set.indicator_of_notMem ?_ _
      intro hm
      have := (mem_Cev_iff hw k _).1 hm.1
      rw [ht] at this
      exact absurd this (not_le.2 (WithTop.coe_lt_top _))
    simp only [h0, liminf_const, ENNReal.ofReal_zero]
  | coe t =>
    have hn : ∀ n, phiN k u v n w = ENNReal.ofReal (Real.exp (-u * (AV2.grid n ⌈t * 2 ^ n⌉₊ : ℝ)
        - v * Rp w (AV2.grid n ⌈t * 2 ^ n⌉₊))) := by
      intro n
      unfold phiN
      rw [tsum_eq_single ⌈t * 2 ^ n⌉₊]
      · rw [Set.indicator_of_mem ((mem_Hset_iff hw k n _ t ht).2 rfl), Rp_eq_reflQ hw]
      · intro j hj
        exact Set.indicator_of_notMem (fun hm => hj ((mem_Hset_iff hw k n j t ht).1 hm)) _
    simp only [hn]
    have hc : ContinuousWithinAt (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (-u * (s : ℝ)
        - v * Rp w s))) (Set.Ici t) t :=
      ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (Real.continuous_exp.continuousAt.comp_continuousWithinAt
          ((continuousWithinAt_const.mul NNReal.continuous_coe.continuousWithinAt).sub
            (continuousWithinAt_const.mul (Rp_rc hw t))))
    exact (hc.tendsto.comp (AV2.grid_tendsto t)).liminf_eq

lemma good_path {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hL : Shared.IsSNLevy P X) (ω : Ω) : Good (fun t => X t ω) :=
  ⟨hL.start_zero ω, hL.right_continuous ω, hL.left_limits ω, hL.no_positive_jumps ω⟩

lemma good_post {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hL : Shared.IsSNLevy P X) (T : ℝ≥0) (ω : Ω) : Good (postPath X T ω) := by
  have hll : ∀ t : ℝ≥0, 0 < t → ∃ l, Tendsto (fun r => X (T + r) ω) (𝓝[<] t) (𝓝 l) ∧
      Function.leftLim (fun r => X r ω) (T + t) = l := by
    intro t ht
    have hTt : 0 < T + t := lt_of_lt_of_le ht le_add_self
    obtain ⟨l, hl⟩ := hL.left_limits ω (T + t) hTt
    have : (𝓝[<] (T + t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hTt⟩
    refine ⟨l, ?_, leftLim_eq_of_tendsto hl⟩
    have h1 : Tendsto (fun r : ℝ≥0 => T + r) (𝓝[<] t) (𝓝[<] (T + t)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact add_lt_add_right hr T
    exact hl.comp h1
  refine ⟨by simp [postPath], post_rc hL T ω, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨l, hl, -⟩ := hll t ht
    exact ⟨l - X T ω, hl.sub tendsto_const_nhds⟩
  · obtain ⟨l, hl, hle⟩ := hll t ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have e : Function.leftLim (postPath X T ω) t = l - X T ω :=
      leftLim_eq_of_tendsto (hl.sub tendsto_const_nhds)
    rw [e]
    have := hL.no_positive_jumps ω (T + t) (lt_of_lt_of_le ht le_add_self)
    rw [hle] at this
    simp only [postPath]
    linarith

end Avram2004.EX.CSAND



set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.CSAND

open Avram2004.Markov92562e40 Avram2004.Canadized

lemma exitRefl_eq {Ω : Type*} (s x : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Exit.refl s x X t ω = Shared.refl s x X t ω := rfl

lemma exitTau_eq {Ω : Type*} (s x : ℝ) (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) :
    Exit.tau s x X k ω = Shared.tau s x X k ω := rfl

lemma tau_eq_hitG {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hL : Shared.IsSNLevy P X) (z k : ℝ) (ω : Ω) :
    Shared.tau 0 (-z) X k ω = hitG (fun t => Shared.refl 0 (-z) X t ω) k := by
  have hnn := AV2.refl_nonneg hL 0 (-z) ω
  unfold Shared.tau hitG
  congr 1
  funext s
  apply iInf_congr_Prop
  show Shared.refl 0 (-z) X s ω ∉ Set.Ico 0 k ↔ k ≤ Shared.refl 0 (-z) X s ω
  simp only [Set.mem_Ico, not_and, not_lt]
  exact ⟨fun h => h (hnn s), fun h _ => h⟩
  exact fun _ => rfl

lemma Y_hitS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hL : Shared.IsSNLevy P X) {z c : ℝ} (hzc : z ≤ c) (ω : Ω) (t : ℝ≥0)
    (hT : hitS (fun t => X t ω) c = t) : Shared.refl 0 (-z) X t ω = 0 := by
  obtain ⟨hlt, hge⟩ := hitS_eq_coe (hL.right_continuous ω) hT
  have hsup : sSup ((fun u => -z + X u ω) '' Icc 0 t) = -z + X t ω := by
    apply le_antisymm
    · refine supI_le _ _ fun r hr => ?_
      rcases eq_or_lt_of_le hr with h | h
      · rw [h]
      · have := hlt r h
        linarith
    · exact PathCR.le_supIcc _ (AV2.path_rc hL (-z) ω) (AV2.path_ll hL (-z) ω) le_rfl
  unfold Shared.refl Shared.runMax
  rw [hsup, max_eq_right (by linarith)]
  ring

lemma refl_shift0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hL : Shared.IsSNLevy P X) (z : ℝ) (t r : ℝ≥0) (ω : Ω)
    (h : Shared.refl 0 (-z) X t ω = 0) :
    Shared.refl 0 (-z) X (t + r) ω = Rp (postPath X t ω) r := by
  rw [refl_shift_G hL 0 (-z) t r ω, h]
  unfold Shared.refl Shared.runMax Rp postPath
  simp only [zero_add]

lemma path_restart {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hL : Shared.IsSNLevy P X) {z c k u v : ℝ} (hzc : z ≤ c) (ω : Ω) (t : ℝ≥0)
    (hT : hitS (fun t => X t ω) c = t) (htτ : (t : WithTop ℝ≥0) < Shared.tau 0 (-z) X k ω) :
    Exit.exitFunctional 0 (-z) X k u v ω = Real.exp (-u * t) * Fp k u v (postPath X t ω) := by
  have hY0 := Y_hitS hL hzc ω t hT
  have hpost := good_post hL t ω
  have hshift : ∀ r, Shared.refl 0 (-z) X (t + r) ω = Rp (postPath X t ω) r :=
    fun r => refl_shift0 hL z t r ω hY0
  have hrc := AV2.refl_rc hL 0 (-z) ω
  rw [tau_eq_hitG hL] at htτ
  have hbefore := (lt_hitG_iff hrc k t).1 htτ
  have hafter : ∀ r : ℝ≥0, t < r → Shared.refl 0 (-z) X r ω = Rp (postPath X t ω) (r - t) := by
    intro r hr
    rw [← hshift, add_tsub_cancel_of_le hr.le]
  unfold Exit.exitFunctional
  rw [exitTau_eq, tau_eq_hitG hL]
  unfold Fp
  cases hh : hitG (Rp (postPath X t ω)) k with
  | top =>
    have : hitG (fun t => Shared.refl 0 (-z) X t ω) k = ⊤ := by
      apply wt_eq_of_iff
      intro s
      rw [hitG_le_iff hrc]
      constructor
      · rintro ⟨r, -, hr⟩
        rcases le_or_gt r t with hrt | hrt
        · exact absurd (hbefore r hrt) (not_lt.2 hr)
        · rw [hafter r hrt] at hr
          have := hitG_le_of hr
          rw [hh] at this
          exact absurd this (not_le.2 (WithTop.coe_lt_top _))
      · intro h; exact absurd h (not_le.2 (WithTop.coe_lt_top _))
    rw [this]
    simp
  | coe t' =>
    obtain ⟨hk', -⟩ := hitG_eq_coe (Rp_rc hpost) hh
    have : hitG (fun t => Shared.refl 0 (-z) X t ω) k = ((t + t' : ℝ≥0) : WithTop ℝ≥0) := by
      apply wt_eq_of_iff
      intro s
      rw [hitG_le_iff hrc, WithTop.coe_le_coe]
      constructor
      · rintro ⟨r, hrs, hr⟩
        rcases le_or_gt r t with hrt | hrt
        · exact absurd (hbefore r hrt) (not_lt.2 hr)
        · rw [hafter r hrt] at hr
          have := hitG_le_of hr
          rw [hh, WithTop.coe_le_coe] at this
          calc t + t' ≤ t + (r - t) := add_le_add_right this t
            _ = r := add_tsub_cancel_of_le hrt.le
            _ ≤ s := hrs
      · intro h
        exact ⟨t + t', h, by rw [hshift]; exact hk'⟩
    rw [this]
    show Real.exp (-u * ((t + t' : ℝ≥0) : ℝ) - v * Exit.refl 0 (-z) X (t + t') ω) = _
    rw [exitRefl_eq, hshift, ← Real.exp_add]
    push_cast
    ring_nf

lemma hitS_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (c : ℝ) :
    IsStoppingTime 𝓕 (fun ω => hitS (fun t => X t ω) c) := by
  have := hX.right_continuous_filtration
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro i
  have heq : {ω | hitS (fun t => X t ω) c < (i : WithTop ℝ≥0)} =
      ⋃ q : ℚ, {ω | Real.toNNReal q < i ∧ c < X (Real.toNNReal q) ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, hitS_lt_iff]
    constructor
    · intro h
      exact exists_rat_hit _ (hX.isSNLevy.right_continuous ω) h
    · rintro ⟨q, hq, hq'⟩
      exact ⟨_, hq, hq'⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => ?_
  by_cases h : Real.toNNReal q < i
  · have hm : MeasurableSet[𝓕 (Real.toNNReal q)] (X (Real.toNNReal q) ⁻¹' Set.Ioi c) :=
      (hX.adapted (Real.toNNReal q)) measurableSet_Ioi
    convert 𝓕.mono h.le _ hm using 1
    ext ω
    simp [h]
  · simp [h]

lemma measurableSet_eq_top_of_st {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) : MeasurableSet {ω | τ ω = ⊤} := by
  have hle : ∀ c : ℝ≥0, MeasurableSet {ω | τ ω ≤ (c : WithTop ℝ≥0)} := fun c => 𝓕.le c _ (hτ c)
  have : {ω | τ ω = ⊤} = ⋂ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff, not_le]
    constructor
    · intro h n; rw [h]; exact WithTop.coe_lt_top _
    · intro h
      by_contra hne
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
      obtain ⟨n, hn⟩ := exists_nat_ge r
      have := h n
      rw [← hr] at this
      exact absurd (WithTop.coe_lt_coe.1 this) (not_lt.2 hn)
  rw [this]
  exact MeasurableSet.iInter fun n => (hle n).compl

lemma discount_eq (q : ℝ) (T : WithTop ℝ≥0) :
    Exit.discount q T = if T = ⊤ then 0 else Real.exp (-q * ((WithTop.untopD (0 : ℝ≥0) T : ℝ≥0) : ℝ)) := by
  cases T with
  | top => rfl
  | coe t => simp [Exit.discount]; rfl

lemma measurable_discount {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (q : ℝ) :
    Measurable (fun ω => Exit.discount q (τ ω)) := by
  simp only [discount_eq]
  exact Measurable.ite (measurableSet_eq_top_of_st 𝓕 τ hτ) measurable_const
    (Real.measurable_exp.comp (measurable_const.mul
      (measurable_coe_nnreal_real.comp (measurable_finT 𝓕 τ hτ))))

lemma discount_nonneg (q : ℝ) (T : WithTop ℝ≥0) : 0 ≤ Exit.discount q T := by
  cases T with
  | top => exact le_rfl
  | coe t => exact (Real.exp_pos _).le

lemma discount_le_one {q : ℝ} (hq : 0 ≤ q) (T : WithTop ℝ≥0) : Exit.discount q T ≤ 1 := by
  cases T with
  | top => exact zero_le_one
  | coe t =>
    show Real.exp (-q * (t : ℝ)) ≤ 1
    rw [Real.exp_le_one_iff]
    nlinarith [t.coe_nonneg]

lemma discount_anti {q : ℝ} (hq : 0 ≤ q) {T1 T2 : WithTop ℝ≥0} (h : T1 ≤ T2) :
    Exit.discount q T2 ≤ Exit.discount q T1 := by
  cases T2 with
  | top => exact discount_nonneg q T1
  | coe t2 =>
    cases T1 with
    | top => exact absurd h (not_le.2 (WithTop.coe_lt_top _))
    | coe t1 =>
      show Real.exp (-q * (t2 : ℝ)) ≤ Real.exp (-q * (t1 : ℝ))
      apply Real.exp_le_exp.2
      have : (t1 : ℝ) ≤ t2 := by exact_mod_cast WithTop.coe_le_coe.1 h
      nlinarith

lemma discount_inj {q : ℝ} (hq : 0 < q) {T1 T2 : WithTop ℝ≥0}
    (h : Exit.discount q T1 = Exit.discount q T2) : T1 = T2 := by
  cases T1 with
  | top =>
    cases T2 with
    | top => rfl
    | coe t2 =>
      exact absurd h (ne_of_lt (Real.exp_pos (-q * (t2 : ℝ))))
  | coe t1 =>
    cases T2 with
    | top => exact absurd h (ne_of_gt (Real.exp_pos (-q * (t1 : ℝ))))
    | coe t2 =>
      have h' : Real.exp (-q * (t1 : ℝ)) = Real.exp (-q * (t2 : ℝ)) := h
      rw [Real.exp_eq_exp] at h'
      have : (t1 : ℝ) = t2 := by
        have := mul_left_cancel₀ (neg_ne_zero.2 hq.ne') h'
        exact this
      rw [NNReal.coe_inj.1 this]

lemma integrable_discount_Tplus {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {y b : ℝ} (hyb : y < b) :
    Integrable (fun ω => Exit.discount q (Exit.Tplus y X b ω)) P := by
  by_contra hni
  have h := S_up_laplace 𝓕 P X hX hq hyb
  rw [integral_undef hni] at h
  exact absurd h (ne_of_lt (Real.exp_pos _))

lemma hitS_ae_Tplus {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {c : ℝ} (hc : 0 < c) : ∀ᵐ ω ∂P, hitS (fun t => X t ω) c = Exit.Tplus 0 X c ω := by
  have hL := hX.isSNLevy
  have hT := hitS_isStoppingTime 𝓕 P X hX c
  set D1 : Ω → ℝ := fun ω => Exit.discount 1 (Exit.Tplus 0 X c ω)
  set D2 : Ω → ℝ := fun ω => Exit.discount 1 (hitS (fun t => X t ω) c)
  have hle1 : ∀ ω, Exit.Tplus 0 X c ω ≤ hitS (fun t => X t ω) c := by
    intro ω
    refine le_iInf₂ fun t ht => iInf₂_le t ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with h | h
      · have ht' : c < X t ω := ht
        rw [← h, hL.start_zero ω] at ht'
        linarith
      · exact h
    · have ht' : c < X t ω := ht
      simp only [Set.mem_setOf_eq, zero_add]; exact ht'.le
  have hle2 : ∀ c' > c, ∀ ω, hitS (fun t => X t ω) c ≤ Exit.Tplus 0 X c' ω := by
    intro c' hc' ω
    refine le_iInf₂ fun t ht => hitS_le_of ?_
    have : c' ≤ 0 + X t ω := ht.2
    linarith
  have hD2m : Measurable D2 := measurable_discount 𝓕 _ hT 1
  have hD2i : Integrable D2 P := by
    refine Integrable.of_bound hD2m.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (discount_nonneg _ _)]
    exact discount_le_one zero_le_one _
  have hD1i : Integrable D1 P := integrable_discount_Tplus 𝓕 P X hX one_pos hc
  have hI1 : ∫ ω, D1 ω ∂P = Real.exp (-(kap P X 1 * (c - 0))) := S_up_laplace 𝓕 P X hX one_pos hc
  have hI2le : ∫ ω, D2 ω ∂P ≤ ∫ ω, D1 ω ∂P :=
    integral_mono hD2i hD1i fun ω => discount_anti zero_le_one (hle1 ω)
  have hI2ge : Real.exp (-(kap P X 1 * (c - 0))) ≤ ∫ ω, D2 ω ∂P := by
    have hlim : Tendsto (fun c' => Real.exp (-(kap P X 1 * (c' - 0)))) (𝓝[>] c)
        (𝓝 (Real.exp (-(kap P X 1 * (c - 0))))) :=
      ((Real.continuous_exp.comp ((continuous_const.mul
        (continuous_id.sub continuous_const)).neg)).tendsto c).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with c' hc'
    have hc'0 : (0 : ℝ) < c' := lt_trans hc hc'
    rw [← S_up_laplace 𝓕 P X hX one_pos hc'0]
    exact integral_mono (integrable_discount_Tplus 𝓕 P X hX one_pos hc'0) hD2i
      fun ω => discount_anti zero_le_one (hle2 c' hc' ω)
  have hzero : ∫ ω, (D1 - D2) ω ∂P = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub hD1i hD2i]; linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2
    (discount_anti zero_le_one (hle1 ω))) (hD1i.sub hD2i)).1 hzero
  filter_upwards [hae] with ω hω
  have : D1 ω = D2 ω := by
    have := hω; simp only [Pi.sub_apply, Pi.zero_apply] at this; linarith
  exact (discount_inj one_pos this).symm

lemma exitFunctional_eq_Fp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hL : Shared.IsSNLevy P X) (k u v : ℝ) (ω : Ω) :
    Exit.exitFunctional 0 (-0) X k u v ω = Fp k u v (fun t => X t ω) := by
  have hR : ∀ t, Shared.refl 0 (-0) X t ω = Rp (fun t => X t ω) t := by
    intro t
    unfold Shared.refl Shared.runMax Rp
    simp only [neg_zero, zero_add]
  have hτ : Shared.tau 0 (-0) X k ω = hitG (Rp (fun t => X t ω)) k := by
    rw [tau_eq_hitG hL]
    simp only [hR]
  unfold Exit.exitFunctional Fp
  rw [exitTau_eq, hτ]
  cases hitG (Rp (fun t => X t ω)) k with
  | top => rfl
  | coe t => simp only [exitRefl_eq, hR]

theorem restart {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {z c k u v : ℝ} (hzc : z ≤ c) :
    ∫⁻ ω in {ω | hitS (fun t => X t ω) c < Shared.tau 0 (-z) X k ω},
        ENNReal.ofReal (Exit.exitFunctional 0 (-z) X k u v ω) ∂P =
      (∫⁻ ω in {ω | hitS (fun t => X t ω) c < Shared.tau 0 (-z) X k ω},
        ENNReal.ofReal (Real.exp (-u * (finT (fun ω => hitS (fun t => X t ω) c) ω : ℝ))) ∂P) *
      ∫⁻ ω, PhiF k u v (fun t => X t ω) ∂P := by
  have hL := hX.isSNLevy
  set T : Ω → WithTop ℝ≥0 := fun ω => hitS (fun t => X t ω) c with hTdef
  have hT : IsStoppingTime 𝓕 T := hitS_isStoppingTime 𝓕 P X hX c
  have hτ := AV1.tau_isStoppingTime 𝓕 P X hX z k
  set A : Set Ω := {ω | T ω < Shared.tau 0 (-z) X k ω} with hAdef
  have hAT : MeasurableSet[hT.measurableSpace] A := by
    have h := (hτ.measurableSet_stopping_time_le hT).compl
    convert h using 1
    ext ω
    simp only [A, Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
  have hAm : MeasurableSet A := hT.measurableSpace_le _ hAT
  have hfin : Measurable (finT T) := measurable_finT 𝓕 T hT
  have hXm := hL.measurable
  have hpath : Measurable (fun ω (u : ℝ≥0) => X u ω) := measurable_pi_lambda _ fun u => hXm u
  have hAV : ∀ S : Set ℝ≥0, MeasurableSet S → ∀ t : ℝ≥0,
      MeasurableSet[𝓕 t] (A ∩ finT T ⁻¹' S ∩ {ω | finT T ω ≤ t}) := by
    intro S hS t
    have heq : A ∩ finT T ⁻¹' S ∩ {ω | finT T ω ≤ t} =
        (A ∩ {ω | T ω ≤ (t : WithTop ℝ≥0)}) ∩
          ({ω | T ω ≤ (t : WithTop ℝ≥0)} ∩ (fun ω => Shared.stopAt t (T ω)) ⁻¹' S) := by
      ext ω
      simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, finT]
      cases hTω : T ω with
      | top =>
        simp only [not_top_lt, false_and]
      | coe r =>
        simp only [WithTop.untopD_coe, WithTop.coe_le_coe, Shared.stopAt]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, h3⟩, h3, by rw [min_eq_right h3]; exact h2⟩
        · rintro ⟨⟨h1, h3⟩, -, h2⟩
          rw [min_eq_right h3] at h2
          exact ⟨⟨h1, h2⟩, h3⟩
    rw [heq]
    exact (hAT.2 t).inter ((hT t).inter (sm_measurable_stopAt 𝓕 T hT t hS))
  have hF : Measurable (fun p : ℝ≥0 × (ℝ≥0 → ℝ) =>
      ENNReal.ofReal (Real.exp (-u * (p.1 : ℝ))) * PhiF k u v p.2) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (measurable_coe_nnreal_real.comp measurable_fst)))).mul
      ((measurable_PhiF k u v).comp measurable_snd)
  have hsm := sm_freeze 𝓕 P X hX (finT T) hfin hAm hfin hAV hF
  simp only at hsm
  have hL1 : ∫⁻ ω in A, ENNReal.ofReal (Exit.exitFunctional 0 (-z) X k u v ω) ∂P =
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-u * (finT T ω : ℝ))) *
        PhiF k u v (postPath X (finT T ω) ω) ∂P := by
    refine setLIntegral_congr_fun hAm fun ω hω => ?_
    have hne : T ω ≠ ⊤ := ne_top_of_lt hω
    have hTω := sm_coe_finT T ω hne
    rw [PhiF_eq (good_post hL _ ω), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hω' : ((finT T ω : ℝ≥0) : WithTop ℝ≥0) < Shared.tau 0 (-z) X k ω := by
      rw [← hTω]; exact hω
    exact path_restart hL hzc ω (finT T ω) hTω hω'
  rw [hL1, hsm]
  have hK : ∀ ω, ∫⁻ ω', ENNReal.ofReal (Real.exp (-u * (finT T ω : ℝ))) *
      PhiF k u v (fun t => X t ω') ∂P = ENNReal.ofReal (Real.exp (-u * (finT T ω : ℝ))) *
      ∫⁻ ω', PhiF k u v (fun t => X t ω') ∂P := fun ω =>
    lintegral_const_mul _ ((measurable_PhiF k u v).comp hpath)
  simp only [hK]
  exact lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (measurable_coe_nnreal_real.comp hfin))))

end Avram2004.EX.CSAND



set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.CSAND

open Avram2004.Markov92562e40 Avram2004.Canadized

noncomputable def Gp {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (u v : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-u * (t : ℝ) + v * X t ω)

lemma wexp_coe {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (u v : ℝ) (t : ℝ≥0) (ω : Ω) :
    wexp X u v 0 (t : WithTop ℝ≥0) ω = Gp X u v t ω := by
  show Real.exp (-u * (t : ℝ) + v * (0 + X t ω)) = _
  rw [zero_add]; rfl

lemma wexp_top {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (u v : ℝ) (ω : Ω) :
    wexp X u v 0 (⊤ : WithTop ℝ≥0) ω = 0 := rfl

lemma wexp_nonneg {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (u v : ℝ) (T : WithTop ℝ≥0) (ω : Ω) :
    0 ≤ wexp X u v 0 T ω := by
  cases T with
  | top => exact le_rfl
  | coe t => rw [wexp_coe]; exact (Real.exp_pos _).le

section OS

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)

include hX in
lemma measurable_Gp_F (u v : ℝ) (t : ℝ≥0) : Measurable[𝓕 t] (Gp X u v t) :=
  Real.measurable_exp.comp (measurable_const.add (measurable_const.mul (hX.adapted t)))

include hX in
lemma measurable_Gp (u v : ℝ) (t : ℝ≥0) : Measurable (Gp X u v t) :=
  (measurable_Gp_F 𝓕 P X hX u v t).mono (𝓕.le t) le_rfl

include hX in
lemma lintegral_Gp {u v : ℝ} (hv : 0 ≤ v) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Gp X u v t ω) ∂P =
      ENNReal.ofReal (Real.exp (-u * t)) * ENNReal.ofReal (Real.exp (t * Shared.psi P X v)) := by
  have h : ∀ ω, ENNReal.ofReal (Gp X u v t ω) =
      ENNReal.ofReal (Real.exp (-u * t)) * ENNReal.ofReal (Real.exp (v * X t ω)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl
  simp only [h]
  have hm : Measurable (fun ω => ENNReal.ofReal (Real.exp (v * X t ω))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hX.isSNLevy.measurable t)))
  rw [lintegral_const_mul _ hm]
  rw [mgf_exp 𝓕 P X hX hv t]

include hX in
lemma integrable_Gp {u v : ℝ} (hv : 0 ≤ v) (t : ℝ≥0) : Integrable (Gp X u v t) P := by
  refine ⟨(measurable_Gp 𝓕 P X hX u v t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (show 0 ≤ Gp X u v t ω from (Real.exp_pos _).le)),
    lintegral_Gp 𝓕 P X hX hv t]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

include hX in
lemma Gp_step {u v : ℝ} (hv : 0 ≤ v) (hpsi : Shared.psi P X v ≤ u) (t1 Δ : ℝ≥0) (s : Set Ω)
    (hs : MeasurableSet[𝓕 t1] s) :
    ∫⁻ ω in s, ENNReal.ofReal (Gp X u v (t1 + Δ) ω) ∂P ≤
      ∫⁻ ω in s, ENNReal.ofReal (Gp X u v t1 ω) ∂P := by
  have hL := hX.isSNLevy
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-u * Δ)) with hc
  set inc : Ω → ℝ := fun ω => X (t1 + Δ) ω - X t1 ω with hinc
  have hfac : ∀ ω, s.indicator (fun ω => ENNReal.ofReal (Gp X u v (t1 + Δ) ω)) ω =
      s.indicator (fun ω => ENNReal.ofReal (Gp X u v t1 ω) * c) ω *
        ENNReal.ofReal (Real.exp (v * inc ω)) := by
    intro ω
    by_cases hω : ω ∈ s
    · simp only [Set.indicator_of_mem hω, hc, hinc]
      rw [← ENNReal.ofReal_mul (show 0 ≤ Gp X u v t1 ω from (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (mul_nonneg (show 0 ≤ Gp X u v t1 ω from (Real.exp_pos _).le)
          (Real.exp_pos _).le)]
      congr 1
      unfold Gp
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    · simp only [Set.indicator_of_notMem hω, zero_mul]
  have hsm : MeasurableSet s := 𝓕.le t1 _ hs
  rw [← lintegral_indicator hsm, ← lintegral_indicator hsm]
  simp only [hfac]
  have hincm : Measurable inc := (hL.measurable _).sub (hL.measurable _)
  have hgm : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (v * y))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hf' : Measurable[𝓕 t1] (s.indicator (fun ω => ENNReal.ofReal (Gp X u v t1 ω) * c)) :=
    (((measurable_Gp_F 𝓕 P X hX u v t1).ennreal_ofReal).mul_const c).indicator hs
  have hg' : Measurable[MeasurableSpace.comap inc inferInstance]
      (fun ω => ENNReal.ofReal (Real.exp (v * inc ω))) := hgm.comp (comap_measurable inc)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (𝓕.le t1)
    hincm.comap_le (hX.indep_past t1 Δ).symm hf' hg']
  have hid : ∫⁻ ω, ENNReal.ofReal (Real.exp (v * inc ω)) ∂P =
      ENNReal.ofReal (Real.exp (Δ * Shared.psi P X v)) := by
    rw [← mgf_exp 𝓕 P X hX hv Δ]
    exact ((hL.stationary_increments t1 Δ).comp hgm).lintegral_eq
  rw [hid, lintegral_indicator hsm, lintegral_indicator hsm, lintegral_mul_const _
    ((measurable_Gp 𝓕 P X hX u v t1).ennreal_ofReal), mul_assoc]
  have h1 : c * ENNReal.ofReal (Real.exp (Δ * Shared.psi P X v)) ≤ 1 := by
    rw [hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_one.2
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ Δ := Δ.coe_nonneg
    nlinarith
  calc (∫⁻ ω in s, ENNReal.ofReal (Gp X u v t1 ω) ∂P) *
        (c * ENNReal.ofReal (Real.exp (Δ * Shared.psi P X v)))
      ≤ (∫⁻ ω in s, ENNReal.ofReal (Gp X u v t1 ω) ∂P) * 1 := by gcongr
    _ = _ := mul_one _

include hX in
lemma grid_sub {u v : ℝ} (hv : 0 ≤ v) (hpsi : Shared.psi P X v ≤ u) (n : ℕ) :
    Submartingale (fun k ω => -Gp X u v (AV2.grid n k) ω) (AV2.gridFilt 𝓕 n) P := by
  refine submartingale_of_setIntegral_le ?_ ?_ ?_
  · intro k
    exact (measurable_Gp_F 𝓕 P X hX u v _).neg.stronglyMeasurable
  · intro k
    exact (integrable_Gp 𝓕 P X hX hv _).neg
  · intro i j hij s hs
    simp only [integral_neg, neg_le_neg_iff]
    have hgr : AV2.grid n i ≤ AV2.grid n j := AV2.grid_mono n hij
    have hs' : MeasurableSet[𝓕 (AV2.grid n i)] s := hs
    have h := Gp_step 𝓕 P X hX hv hpsi (AV2.grid n i) (AV2.grid n j - AV2.grid n i) s hs'
    rw [add_tsub_cancel_of_le hgr] at h
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω =>
        (show 0 ≤ Gp X u v (AV2.grid n j) ω from (Real.exp_pos _).le))
        ((measurable_Gp 𝓕 P X hX u v _).aestronglyMeasurable),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω =>
        (show 0 ≤ Gp X u v (AV2.grid n i) ω from (Real.exp_pos _).le))
        ((measurable_Gp 𝓕 P X hX u v _).aestronglyMeasurable)]
    refine ENNReal.toReal_mono ?_ h
    refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral s _)
    rw [lintegral_Gp 𝓕 P X hX hv]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

include hX in

lemma disc_os {u v : ℝ} (hv : 0 ≤ v) (hpsi : Shared.psi P X v ≤ u) (n : ℕ) {I J : Ω → ℕ}
    (hI : IsStoppingTime (AV2.gridFilt 𝓕 n) (fun ω => ((I ω : ℕ) : WithTop ℕ)))
    (hJ : IsStoppingTime (AV2.gridFilt 𝓕 n) (fun ω => ((J ω : ℕ) : WithTop ℕ)))
    (hle : ∀ ω, I ω ≤ J ω) (K : ℕ) (hK : ∀ ω, J ω ≤ K) :
    ∫⁻ ω, ENNReal.ofReal (Gp X u v (AV2.grid n (J ω)) ω) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (Gp X u v (AV2.grid n (I ω)) ω) ∂P := by
  have hsub := grid_sub 𝓕 P X hX hv hpsi n
  have hmono := hsub.expected_stoppedValue_mono hI hJ (fun ω => WithTop.coe_le_coe.2 (hle ω))
    (N := K) (fun ω => WithTop.coe_le_coe.2 (hK ω))
  have hintJ := integrable_stoppedValue ℕ hJ (fun k => hsub.2.2 k)
    (N := K) (fun ω => WithTop.coe_le_coe.2 (hK ω))
  have hintI := integrable_stoppedValue ℕ hI (fun k => hsub.2.2 k)
    (N := K) (fun ω => WithTop.coe_le_coe.2 ((hle ω).trans (hK ω)))
  have e : ∀ L : Ω → ℕ, stoppedValue (fun k ω => -Gp X u v (AV2.grid n k) ω)
      (fun ω => ((L ω : ℕ) : WithTop ℕ)) = fun ω => -Gp X u v (AV2.grid n (L ω)) ω := by
    intro L; funext ω; simp only [stoppedValue, AV2.untopA_cast]
  rw [e, e] at hmono
  rw [e] at hintJ hintI
  have hJ' : Integrable (fun ω => Gp X u v (AV2.grid n (J ω)) ω) P := by simpa using hintJ.neg
  have hI' : Integrable (fun ω => Gp X u v (AV2.grid n (I ω)) ω) P := by simpa using hintI.neg
  rw [integral_neg, integral_neg] at hmono
  rw [← ofReal_integral_eq_lintegral_ofReal hJ' (ae_of_all _ fun ω =>
      (show 0 ≤ Gp X u v (AV2.grid n (J ω)) ω from (Real.exp_pos _).le)),
    ← ofReal_integral_eq_lintegral_ofReal hI' (ae_of_all _ fun ω =>
      (show 0 ≤ Gp X u v (AV2.grid n (I ω)) ω from (Real.exp_pos _).le))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end OS

lemma stopAt_mono (t : ℝ≥0) {T1 T2 : WithTop ℝ≥0} (h : T1 ≤ T2) :
    Shared.stopAt t T1 ≤ Shared.stopAt t T2 := by
  cases T2 with
  | top => exact AV2.stopAt_le t T1
  | coe r2 =>
    cases T1 with
    | top => exact absurd h (not_le.2 (WithTop.coe_lt_top _))
    | coe r1 =>
      simp only [Shared.stopAt]
      exact min_le_min le_rfl (WithTop.coe_le_coe.1 h)

lemma gridIdx_mono (n : ℕ) {T1 T2 : WithTop ℝ≥0} (h : T1 ≤ T2) :
    AV2.gridIdx n T1 ≤ AV2.gridIdx n T2 :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_right (stopAt_mono _ h) (by positivity))

lemma gridIdx_coe (n : ℕ) (T : ℝ≥0) (hT : T ≤ n) :
    AV2.gridIdx n (T : WithTop ℝ≥0) = ⌈T * 2 ^ n⌉₊ := by
  simp only [AV2.gridIdx, Shared.stopAt]
  rw [min_eq_right hT]

lemma grid_ceil_le (n : ℕ) (v : ℝ≥0) : AV2.grid n ⌈v * 2 ^ n⌉₊ ≤ v + 1 / 2 ^ n := by
  unfold AV2.grid
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma grid_nat (n N : ℕ) : AV2.grid n (N * 2 ^ n) = (N : ℝ≥0) := by
  unfold AV2.grid
  push_cast
  field_simp

lemma measurable_gridIdx {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) :
    Measurable (fun ω => AV2.gridIdx n (τ ω)) :=
  Nat.measurable_ceil.comp (((sm_measurable_stopAt 𝓕 τ hτ n).mono (𝓕.le n) le_rfl).mul_const _)

lemma Gp_rc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hL : Shared.IsSNLevy P X) (u v : ℝ) (ω : Ω) (T : ℝ≥0) :
    ContinuousWithinAt (fun t => Gp X u v t ω) (Ici T) T :=
  Real.continuous_exp.continuousAt.comp_continuousWithinAt
    ((continuousWithinAt_const.mul NNReal.continuous_coe.continuousWithinAt).add
      (continuousWithinAt_const.mul (hL.right_continuous ω T)))

lemma tendsto_G_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hL : Shared.IsSNLevy P X) (u v : ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (T : ℝ≥0)
    (hT : τ ω = T) :
    Tendsto (fun n => ENNReal.ofReal (Gp X u v (AV2.grid n (AV2.gridIdx n (τ ω))) ω)) atTop
      (𝓝 (ENNReal.ofReal (Gp X u v T ω))) := by
  have hev : ∀ᶠ n in atTop, AV2.grid n (AV2.gridIdx n (τ ω)) = AV2.grid n ⌈T * 2 ^ n⌉₊ := by
    obtain ⟨N, hN⟩ := exists_nat_ge T
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hT, gridIdx_coe n T (hN.trans (by exact_mod_cast hn))]
  have hlim : Tendsto (fun n => AV2.grid n (AV2.gridIdx n (τ ω))) atTop (𝓝[≥] T) :=
    (AV2.grid_tendsto T).congr' (hev.mono fun n hn => hn.symm)
  exact (ENNReal.continuous_ofReal.tendsto _).comp ((Gp_rc hL u v ω T).tendsto.comp hlim)

section OS2

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)

include hX in
lemma measurable_Gp_prod (u v : ℝ) (n : ℕ) :
    Measurable (fun z : ℕ × Ω => Gp X u v (AV2.grid n z.1) z.2) := by
  apply measurable_from_prod_countable_right
  intro j
  exact measurable_Gp 𝓕 P X hX u v (AV2.grid n j)

include hX in
lemma measurable_G_idx (u v : ℝ) (n : ℕ) {I : Ω → ℕ} (hI : Measurable I) :
    Measurable (fun ω => ENNReal.ofReal (Gp X u v (AV2.grid n (I ω)) ω)) :=
  ((measurable_Gp_prod 𝓕 P X hX u v n).comp (hI.prodMk measurable_id)).ennreal_ofReal

lemma tendsto_grid_coe (T : ℝ≥0) :
    Tendsto (fun n => AV2.grid n (AV2.gridIdx n (T : WithTop ℝ≥0))) atTop (𝓝[≥] T) := by
  have hev : ∀ᶠ n in atTop, AV2.grid n (AV2.gridIdx n (T : WithTop ℝ≥0)) =
      AV2.grid n ⌈T * 2 ^ n⌉₊ := by
    obtain ⟨N, hN⟩ := exists_nat_ge T
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [gridIdx_coe n T (hN.trans (by exact_mod_cast hn))]
  exact (AV2.grid_tendsto T).congr' (hev.mono fun n hn => hn.symm)

lemma wexp_eq_ite {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (u v : ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    wexp X u v 0 (τ ω) ω = if τ ω = ⊤ then 0 else Gp X u v (finT τ ω) ω := by
  unfold finT
  cases τ ω with
  | top => rfl
  | coe T => simp only [WithTop.coe_ne_top, if_false, WithTop.untopD_coe]; exact wexp_coe X u v T ω

include hX in
lemma measurable_wexp_st (u v : ℝ) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) :
    Measurable (fun ω => wexp X u v 0 (τ ω) ω) := by
  have hL := hX.isSNLevy
  have hj : Measurable (fun p : ℝ≥0 × Ω => Gp X u v p.1 p.2) :=
    measurable_joint_of_rc (fun t ω => Gp X u v t ω) (fun t => measurable_Gp 𝓕 P X hX u v t)
      (fun ω t => Gp_rc hL u v ω t)
  simp only [wexp_eq_ite]
  exact Measurable.ite (measurableSet_eq_top_of_st 𝓕 τ hτ) measurable_const
    (hj.comp ((measurable_finT 𝓕 τ hτ).prodMk measurable_id))

include hX in

theorem os_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hpsi : Shared.psi P X v < u)
    (hSup : ∀ M : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (Real.exp (v * sSup ((fun t => X t ω) '' Icc 0 M)))
      ∂P ≠ ⊤)
    (σ ρ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ) (hρ : IsStoppingTime 𝓕 ρ)
    (hle : ∀ ω, σ ω ≤ ρ ω) :
    ∫⁻ ω, ENNReal.ofReal (wexp X u v 0 (ρ ω) ω) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (wexp X u v 0 (σ ω) ω) ∂P := by
  have hL := hX.isSNLevy
  set Fσ : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (Gp X u v (AV2.grid n (AV2.gridIdx n (σ ω))) ω) with hFσ
  set Fρ : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (Gp X u v (AV2.grid n (AV2.gridIdx n (ρ ω))) ω) with hFρ
  have hFσm : ∀ n, Measurable (Fσ n) := fun n =>
    measurable_G_idx 𝓕 P X hX u v n (measurable_gridIdx 𝓕 σ hσ n)
  have hFρm : ∀ n, Measurable (Fρ n) := fun n =>
    measurable_G_idx 𝓕 P X hX u v n (measurable_gridIdx 𝓕 ρ hρ n)
  have hdisc : ∀ n, ∫⁻ ω, Fρ n ω ∂P ≤ ∫⁻ ω, Fσ n ω ∂P := fun n =>
    disc_os 𝓕 P X hX hv hpsi.le n (AV2.gridIdx_stopping 𝓕 σ hσ n)
      (AV2.gridIdx_stopping 𝓕 ρ hρ n) (fun ω => gridIdx_mono n (hle ω)) _
      (fun ω => AV2.gridIdx_le n (ρ ω))

  have hfatou : ∫⁻ ω, ENNReal.ofReal (wexp X u v 0 (ρ ω) ω) ∂P ≤
      liminf (fun n => ∫⁻ ω, Fρ n ω ∂P) atTop := by
    calc ∫⁻ ω, ENNReal.ofReal (wexp X u v 0 (ρ ω) ω) ∂P
        ≤ ∫⁻ ω, liminf (fun n => Fρ n ω) atTop ∂P := by
          refine lintegral_mono fun ω => ?_
          cases hρω : ρ ω with
          | top => rw [wexp_top, ENNReal.ofReal_zero]; exact zero_le
          | coe T =>
            rw [wexp_coe, ← (tendsto_G_grid hL u v ρ ω T hρω).liminf_eq]
      _ ≤ liminf (fun n => ∫⁻ ω, Fρ n ω ∂P) atTop :=
          lintegral_liminf_le' fun n => (hFρm n).aemeasurable

  set cN : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (Real.exp (-u * (N : ℝ≥0))) *
    ENNReal.ofReal (Real.exp ((N : ℝ≥0) * Shared.psi P X v)) with hcN
  have hbound : ∀ N : ℕ, liminf (fun n => ∫⁻ ω, Fσ n ω ∂P) atTop ≤
      ∫⁻ ω, ENNReal.ofReal (wexp X u v 0 (σ ω) ω) ∂P + cN N := by
    intro N
    set A : Set Ω := {ω | σ ω < ((N : ℝ≥0) : WithTop ℝ≥0)} with hAdef
    have hA : MeasurableSet A := 𝓕.le _ _ (hσ.measurableSet_lt _)

    have htail : ∀ n, N ≤ n → ∫⁻ ω in Aᶜ, Fσ n ω ∂P ≤ cN N := by
      intro n hn
      set J : Ω → ℕ := fun ω => max (AV2.gridIdx n (σ ω)) (N * 2 ^ n) with hJ
      have hJst : IsStoppingTime (AV2.gridFilt 𝓕 n) (fun ω => ((J ω : ℕ) : WithTop ℕ)) := by
        intro i
        have heq : {ω | ((J ω : ℕ) : WithTop ℕ) ≤ (i : WithTop ℕ)} =
            {ω | ((AV2.gridIdx n (σ ω) : ℕ) : WithTop ℕ) ≤ (i : WithTop ℕ)} ∩
              {_ω | (((N * 2 ^ n : ℕ)) : WithTop ℕ) ≤ (i : WithTop ℕ)} := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_inter_iff, hJ]
          norm_cast
          exact max_le_iff
        change MeasurableSet[AV2.gridFilt 𝓕 n i]
          {ω | ((J ω : ℕ) : WithTop ℕ) ≤ (i : WithTop ℕ)}
        rw [heq]
        exact (AV2.gridIdx_stopping 𝓕 σ hσ n i).inter (MeasurableSet.const _)
      have hIst : IsStoppingTime (AV2.gridFilt 𝓕 n)
          (fun _ : Ω => (((N * 2 ^ n : ℕ) : ℕ) : WithTop ℕ)) :=
        isStoppingTime_const _ _
      have hd := disc_os 𝓕 P X hX hv hpsi.le n (I := fun _ => N * 2 ^ n) (J := J) hIst hJst
        (fun ω => le_max_right _ _) (max ⌈(n : ℝ≥0) * 2 ^ n⌉₊ (N * 2 ^ n))
        (fun ω => max_le_max (AV2.gridIdx_le n (σ ω)) le_rfl)
      simp only [grid_nat] at hd
      rw [lintegral_Gp 𝓕 P X hX hv] at hd
      have hon : ∀ ω ∈ Aᶜ, Fσ n ω = ENNReal.ofReal (Gp X u v (AV2.grid n (J ω)) ω) := by
        intro ω hω
        have hge : (N : ℝ≥0) ≤ Shared.stopAt (n : ℝ≥0) (σ ω) := by
          simp only [hAdef, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hω
          cases hσω : σ ω with
          | top => simp only [Shared.stopAt]; exact_mod_cast hn
          | coe r =>
            rw [hσω] at hω
            simp only [Shared.stopAt]
            exact le_min (by exact_mod_cast hn) (WithTop.coe_le_coe.1 hω)
        have hidx : N * 2 ^ n ≤ AV2.gridIdx n (σ ω) := by
          unfold AV2.gridIdx
          rw [← Nat.ceil_natCast (R := ℝ≥0) (N * 2 ^ n)]
          refine Nat.ceil_mono ?_
          push_cast
          exact mul_le_mul_of_nonneg_right hge (by positivity)
        simp only [hFσ, hJ, max_eq_left hidx]
      calc ∫⁻ ω in Aᶜ, Fσ n ω ∂P
          = ∫⁻ ω in Aᶜ, ENNReal.ofReal (Gp X u v (AV2.grid n (J ω)) ω) ∂P :=
            setLIntegral_congr_fun hA.compl hon
        _ ≤ ∫⁻ ω, ENNReal.ofReal (Gp X u v (AV2.grid n (J ω)) ω) ∂P :=
            setLIntegral_le_lintegral _ _
        _ ≤ cN N := hd

    have hmain : Tendsto (fun n => ∫⁻ ω in A, Fσ n ω ∂P) atTop
        (𝓝 (∫⁻ ω in A, ENNReal.ofReal (wexp X u v 0 (σ ω) ω) ∂P)) := by
      set B : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp
        (v * sSup ((fun t => X t ω) '' Icc 0 ((N : ℝ≥0) + 1)))) with hB
      refine tendsto_lintegral_filter_of_dominated_convergence B
        (Eventually.of_forall hFσm) ?_ ?_ ?_
      · filter_upwards [eventually_ge_atTop N] with n hn
        rw [ae_restrict_iff' hA]
        refine Eventually.of_forall fun ω hω => ?_
        simp only [hAdef, Set.mem_setOf_eq] at hω
        obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hω)
        rw [← hT] at hω
        have hTN : T < N := WithTop.coe_lt_coe.1 hω
        have hTn : T ≤ n := hTN.le.trans (by exact_mod_cast hn)
        simp only [hFσ, ← hT, gridIdx_coe n T hTn]
        set g := AV2.grid n ⌈T * 2 ^ n⌉₊
        have hg : g ≤ (N : ℝ≥0) + 1 := by
          have h1 := grid_ceil_le n T
          have h2 : (1 : ℝ≥0) / 2 ^ n ≤ 1 := by
            rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
          calc g ≤ T + 1 / 2 ^ n := h1
            _ ≤ N + 1 := add_le_add hTN.le h2
        apply ENNReal.ofReal_le_ofReal
        unfold Gp
        apply Real.exp_le_exp.2
        have hX1 : X g ω ≤ sSup ((fun t => X t ω) '' Icc 0 ((N : ℝ≥0) + 1)) :=
          PathCR.le_supIcc _ (hL.right_continuous ω) (hL.left_limits ω) hg
        have : 0 ≤ u * (g : ℝ) := mul_nonneg hu g.coe_nonneg
        nlinarith
      · exact ne_top_of_le_ne_top (hSup _) (setLIntegral_le_lintegral _ _)
      · rw [ae_restrict_iff' hA]
        refine Eventually.of_forall fun ω hω => ?_
        simp only [hAdef, Set.mem_setOf_eq] at hω
        obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hω)
        rw [← hT, wexp_coe]
        exact tendsto_G_grid hL u v σ ω T hT.symm
    have hsplit : ∀ n, ∫⁻ ω, Fσ n ω ∂P = ∫⁻ ω in A, Fσ n ω ∂P + ∫⁻ ω in Aᶜ, Fσ n ω ∂P :=
      fun n => (lintegral_add_compl _ hA).symm
    calc liminf (fun n => ∫⁻ ω, Fσ n ω ∂P) atTop
        ≤ liminf (fun n => ∫⁻ ω in A, Fσ n ω ∂P + cN N) atTop := by
          refine liminf_le_liminf ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          rw [hsplit n]
          exact add_le_add le_rfl (htail n hn)
      _ = ∫⁻ ω in A, ENNReal.ofReal (wexp X u v 0 (σ ω) ω) ∂P + cN N :=
          (hmain.add tendsto_const_nhds).liminf_eq
      _ ≤ ∫⁻ ω, ENNReal.ofReal (wexp X u v 0 (σ ω) ω) ∂P + cN N :=
          add_le_add (setLIntegral_le_lintegral _ _) le_rfl
  have hall : ∀ N : ℕ, ∫⁻ ω, ENNReal.ofReal (wexp X u v 0 (ρ ω) ω) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (wexp X u v 0 (σ ω) ω) ∂P + cN N := fun N =>
    hfatou.trans ((liminf_le_liminf (Eventually.of_forall hdisc)).trans (hbound N))
  have hc0 : Tendsto cN atTop (𝓝 0) := by
    have he : ∀ N : ℕ, cN N = ENNReal.ofReal (Real.exp (-((u - Shared.psi P X v) * N))) := by
      intro N
      show ENNReal.ofReal (Real.exp (-u * ((N : ℝ≥0) : ℝ))) *
        ENNReal.ofReal (Real.exp (((N : ℝ≥0) : ℝ) * Shared.psi P X v)) = _
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [show cN = fun N : ℕ => ENNReal.ofReal (Real.exp (-((u - Shared.psi P X v) * N)))
      from funext he, ← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hpsi))
  have hlim := (tendsto_const_nhds (x := ∫⁻ ω, ENNReal.ofReal (wexp X u v 0 (σ ω) ω) ∂P)).add hc0
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hall

end OS2

end Avram2004.EX.CSAND



set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.CSAND

open Avram2004.Markov92562e40 Avram2004.Canadized

section D

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)

include hX in

theorem expSup_finite {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hvk : v < kap P X u) (M : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (v * sSup ((fun t => X t ω) '' Icc 0 M))) ∂P ≠ ⊤ := by
  have hL := hX.isSNLevy
  set S : Ω → ℝ := fun ω => sSup ((fun t => X t ω) '' Icc 0 M) with hS
  have hSm : Measurable S := by
    have h := (AV1.measurable_sup 𝓕 P X hX 0 M).mono (𝓕.le M) le_rfl
    simpa only [zero_add] using h
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => by
    have := PathCR.le_supIcc _ (hL.right_continuous ω) (hL.left_limits ω)
      (show (0 : ℝ≥0) ≤ M from bot_le)
    rw [hL.start_zero ω] at this
    exact this
  set Φ := kap P X u with hΦ
  have hset : ∀ j : ℕ, MeasurableSet {ω | (j : ℝ) < S ω} := fun j =>
    measurableSet_lt measurable_const hSm
  have htail : ∀ j : ℕ, P {ω | (j : ℝ) < S ω} ≤
      ENNReal.ofReal (Real.exp (u * M)) * ENNReal.ofReal (Real.exp (-(Φ * j))) := by
    intro j
    rcases Nat.eq_zero_or_pos j with h0 | hj
    · subst h0
      calc P {ω | ((0 : ℕ) : ℝ) < S ω} ≤ 1 := prob_le_one
        _ ≤ ENNReal.ofReal (Real.exp (u * M)) * ENNReal.ofReal (Real.exp (-(Φ * ((0 : ℕ) : ℝ)))) := by
          simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
          exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
    · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
      have hint := integrable_discount_Tplus 𝓕 P X hX hu hj'
      have hval := S_up_laplace 𝓕 P X hX hu hj'
      have hsub : {ω | (j : ℝ) < S ω} ⊆ {ω | ENNReal.ofReal (Real.exp (-u * M)) ≤
          ENNReal.ofReal (Exit.discount u (Exit.Tplus 0 X j ω))} := by
        intro ω hω
        obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (PathCR.supIcc_nonempty _ M) hω
        have hy' : (j : ℝ) < X t ω := hy
        have htpos : 0 < t := by
          rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with h | h
          · rw [← h, hL.start_zero ω] at hy'; linarith
          · exact h
        have hT : Exit.Tplus 0 X j ω ≤ t := iInf₂_le t ⟨htpos, by simp only [zero_add]; exact hy.le⟩
        apply ENNReal.ofReal_le_ofReal
        calc Real.exp (-u * M) ≤ Real.exp (-u * t) := by
              apply Real.exp_le_exp.2
              have : (t : ℝ) ≤ M := by exact_mod_cast ht.2
              nlinarith
          _ = Exit.discount u (t : WithTop ℝ≥0) := rfl
          _ ≤ Exit.discount u (Exit.Tplus 0 X j ω) := discount_anti hu.le hT
      have hmk := mul_meas_ge_le_lintegral₀ hint.aemeasurable.ennreal_ofReal
        (ENNReal.ofReal (Real.exp (-u * M)))
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => discount_nonneg _ _),
        hval, sub_zero] at hmk
      have h1 : ENNReal.ofReal (Real.exp (u * M)) * ENNReal.ofReal (Real.exp (-u * M)) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp
      calc P {ω | (j : ℝ) < S ω} ≤ P {ω | ENNReal.ofReal (Real.exp (-u * M)) ≤
            ENNReal.ofReal (Exit.discount u (Exit.Tplus 0 X j ω))} := measure_mono hsub
        _ = ENNReal.ofReal (Real.exp (u * M)) * (ENNReal.ofReal (Real.exp (-u * M)) *
            P {ω | ENNReal.ofReal (Real.exp (-u * M)) ≤
              ENNReal.ofReal (Exit.discount u (Exit.Tplus 0 X j ω))}) := by
          rw [← mul_assoc, h1, one_mul]
        _ ≤ _ := by gcongr
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (v * S ω)) ≤ 1 + ∑' j : ℕ,
      {ω | (j : ℝ) < S ω}.indicator (fun _ => ENNReal.ofReal (Real.exp (v * (j + 1)))) ω := by
    intro ω
    rcases Nat.eq_zero_or_pos ⌈S ω⌉₊ with h0 | hpos
    · have : S ω = 0 := le_antisymm (Nat.ceil_eq_zero.1 h0) (hS0 ω)
      rw [this, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact le_self_add
    · set j := ⌈S ω⌉₊ - 1 with hjdef
      have hjc : j + 1 = ⌈S ω⌉₊ := by omega
      have hjS : (j : ℝ) < S ω := Nat.lt_ceil.1 (by omega)
      have hSj : S ω ≤ j + 1 := by
        have := Nat.le_ceil (S ω)
        rw [← hjc] at this
        exact_mod_cast this
      calc ENNReal.ofReal (Real.exp (v * S ω)) ≤ ENNReal.ofReal (Real.exp (v * (j + 1))) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hSj hv))
        _ = {ω | (j : ℝ) < S ω}.indicator (fun _ => ENNReal.ofReal (Real.exp (v * (j + 1)))) ω :=
            (Set.indicator_of_mem (s := {ω | (j : ℝ) < S ω}) hjS
              (fun _ => ENNReal.ofReal (Real.exp (v * (j + 1))))).symm
        _ ≤ ∑' j : ℕ, {ω | (j : ℝ) < S ω}.indicator
              (fun _ => ENNReal.ofReal (Real.exp (v * (j + 1)))) ω :=
            ENNReal.le_tsum (f := fun j : ℕ => {ω | (j : ℝ) < S ω}.indicator
              (fun _ => ENNReal.ofReal (Real.exp (v * (j + 1)))) ω) j
        _ ≤ _ := le_add_self
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_tsum (fun j => (measurable_const.indicator (hset j)).aemeasurable)]
  simp only [lintegral_indicator_const (hset _)]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩
  have hterm : ∀ j : ℕ, ENNReal.ofReal (Real.exp (v * (j + 1))) * P {ω | (j : ℝ) < S ω} ≤
      ENNReal.ofReal (Real.exp v * Real.exp (u * M)) * ENNReal.ofReal (Real.exp (v - Φ)) ^ j := by
    intro j
    calc ENNReal.ofReal (Real.exp (v * (j + 1))) * P {ω | (j : ℝ) < S ω}
        ≤ ENNReal.ofReal (Real.exp (v * (j + 1))) * (ENNReal.ofReal (Real.exp (u * M)) *
            ENNReal.ofReal (Real.exp (-(Φ * j)))) := by gcongr; exact htail j
      _ = _ := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tsum_geometric_lt_top.2 ?_).ne
  rw [ENNReal.ofReal_lt_one]
  exact Real.exp_lt_one_iff.2 (by linarith)

include hX in

theorem os_event {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hvk : v < kap P X u)
    (σ ρ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ) (hρ : IsStoppingTime 𝓕 ρ)
    (hle : ∀ ω, σ ω ≤ ρ ω) {B : Set Ω} (hB : MeasurableSet B) (heq : ∀ ω ∉ B, σ ω = ρ ω) :
    ∫⁻ ω in B, ENNReal.ofReal (wexp X u v 0 (ρ ω) ω) ∂P ≤
      ∫⁻ ω in B, ENNReal.ofReal (wexp X u v 0 (σ ω) ω) ∂P := by
  have hpsi : Shared.psi P X v < u := (psi_lt_iff 𝓕 P X hX hu hv).2 hvk
  have hSup := expSup_finite 𝓕 P X hX hu hv hvk
  have hos := os_le 𝓕 P X hX hu.le hv hpsi hSup σ ρ hσ hρ hle
  have hos0 := os_le 𝓕 P X hX hu.le hv hpsi hSup (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) σ
    (isStoppingTime_const _ _) hσ (fun ω => bot_le)
  have h0 : ∫⁻ ω, ENNReal.ofReal (wexp X u v 0 ((0 : ℝ≥0) : WithTop ℝ≥0) ω) ∂P = 1 := by
    have : ∀ ω, wexp X u v 0 ((0 : ℝ≥0) : WithTop ℝ≥0) ω = 1 := by
      intro ω
      rw [wexp_coe]
      unfold Gp
      simp [hX.isSNLevy.start_zero ω]
    rw [lintegral_congr (g := fun _ => (1 : ℝ≥0∞)) (fun ω => by rw [this ω, ENNReal.ofReal_one])]
    simp
  rw [h0] at hos0
  rw [← lintegral_add_compl (fun ω => ENNReal.ofReal (wexp X u v 0 (ρ ω) ω)) hB,
    ← lintegral_add_compl (fun ω => ENNReal.ofReal (wexp X u v 0 (σ ω) ω)) hB] at hos
  have hc : ∫⁻ ω in Bᶜ, ENNReal.ofReal (wexp X u v 0 (ρ ω) ω) ∂P =
      ∫⁻ ω in Bᶜ, ENNReal.ofReal (wexp X u v 0 (σ ω) ω) ∂P :=
    setLIntegral_congr_fun hB.compl fun ω hω => by rw [heq ω hω]
  rw [hc] at hos
  have hfin : ∫⁻ ω in Bᶜ, ENNReal.ofReal (wexp X u v 0 (σ ω) ω) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hos0)
      (setLIntegral_le_lintegral _ _)
  exact (ENNReal.add_le_add_iff_right hfin).1 hos

end D

end Avram2004.EX.CSAND



set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.CSAND

open Avram2004.Markov92562e40 Avram2004.Canadized

section Path

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

lemma Tminus_eq_hitG (hL : Shared.IsSNLevy P X) {a : ℝ} (ha : a < 0) (ω : Ω) :
    Exit.Tminus 0 X a ω = hitG (fun t => -X t ω) (-a) := by
  have hset : {t : ℝ≥0 | 0 < t ∧ 0 + X t ω ≤ a} = {t | -a ≤ -X t ω} := by
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨-, h⟩; linarith
    · intro h
      refine ⟨?_, by linarith⟩
      rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with h0 | h0
      · rw [← h0, hL.start_zero ω] at h; linarith
      · exact h0
  unfold Exit.Tminus hitG
  rw [hset]

lemma negX_rc (hL : Shared.IsSNLevy P X) (ω : Ω) :
    ∀ s, ContinuousWithinAt (fun t => -X t ω) (Ici s) s :=
  fun s => (hL.right_continuous ω s).neg

lemma Y_low (z : ℝ) (ω : Ω) (t : ℝ≥0) : z - X t ω ≤ Shared.refl 0 (-z) X t ω := by
  unfold Shared.refl Shared.runMax
  have := le_max_left (0 : ℝ) (sSup ((fun u => -z + X u ω) '' Icc 0 t))
  linarith

lemma Y_up {z c : ℝ} (hzc : z ≤ c) (ω : Ω) (t : ℝ≥0) (hall : ∀ r ≤ t, X r ω ≤ c) :
    Shared.refl 0 (-z) X t ω ≤ c - X t ω := by
  unfold Shared.refl Shared.runMax
  have hs : sSup ((fun u => -z + X u ω) '' Icc 0 t) ≤ c - z :=
    supI_le _ _ fun r hr => by have := hall r hr; linarith
  have : max 0 (sSup ((fun u => -z + X u ω) '' Icc 0 t)) ≤ c - z :=
    max_le (by linarith) hs
  linarith

variable (hL : Shared.IsSNLevy P X) {z c k : ℝ} (ω : Ω)
include hL

lemma ev1 (hzc : z ≤ c) (hck : c < k) (hk : 0 < k)
    (h : hitS (fun t => X t ω) c < Exit.Tminus 0 X (c - k) ω) :
    hitS (fun t => X t ω) c < Shared.tau 0 (-z) X k ω := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
  rw [← ht] at h ⊢
  obtain ⟨hlt, -⟩ := hitS_eq_coe (hL.right_continuous ω) ht.symm
  rw [Tminus_eq_hitG hL (by linarith), lt_hitG_iff (negX_rc hL ω)] at h
  rw [tau_eq_hitG hL, lt_hitG_iff (AV2.refl_rc hL 0 (-z) ω)]
  intro r hr
  rcases eq_or_lt_of_le hr with hrt | hrt
  · rw [hrt, Y_hitS hL hzc ω t ht.symm]; linarith
  · have h1 := Y_up hzc ω r fun r' hr' => hlt r' (lt_of_le_of_lt hr' hrt)
    have h2 := h r hr
    linarith

lemma ev2 (hz : 0 ≤ z) (h : hitS (fun t => X t ω) c < Shared.tau 0 (-z) X k ω) :
    hitS (fun t => X t ω) c < Exit.Tminus 0 X (-k) ω := by
  have hk : 0 < k := by
    by_contra hk
    push Not at hk
    have := tau_eq_hitG hL z k ω
    have h0 : Shared.tau 0 (-z) X k ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := by
      rw [this]; exact hitG_le_of (le_trans hk (AV2.refl_nonneg hL 0 (-z) ω 0))
    exact absurd (lt_of_lt_of_le h (h0.trans bot_le)) (not_lt.2 bot_le)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
  rw [← ht] at h ⊢
  rw [tau_eq_hitG hL, lt_hitG_iff (AV2.refl_rc hL 0 (-z) ω)] at h
  rw [Tminus_eq_hitG hL (by linarith), neg_neg, lt_hitG_iff (negX_rc hL ω)]
  intro r hr
  have := h r hr
  have := Y_low (X := X) z ω r
  linarith

lemma ev3 (hzc : z ≤ c) (hck : c < k)
    (h : Shared.tau 0 (-z) X k ω < hitS (fun t => X t ω) c) :
    Exit.Tminus 0 X (c - k) ω ≤ Shared.tau 0 (-z) X k ω := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
  rw [← ht] at h ⊢
  have hY := (hitG_eq_coe (AV2.refl_rc hL 0 (-z) ω) ((tau_eq_hitG hL z k ω).symm.trans
    ht.symm)).1
  have hall := le_of_lt_hitS h
  have := Y_up hzc ω t hall
  rw [Tminus_eq_hitG hL (by linarith)]
  exact hitG_le_of (by linarith)

lemma ev4 (hz : 0 ≤ z) : Shared.tau 0 (-z) X k ω ≤ Exit.Tminus 0 X (-k) ω := by
  by_cases hk : 0 < k
  · apply wt_le_of_imp
    intro s hs
    rw [Tminus_eq_hitG hL (by linarith), neg_neg, hitG_le_iff (negX_rc hL ω)] at hs
    obtain ⟨r, hrs, hr⟩ := hs
    rw [tau_eq_hitG hL, hitG_le_iff (AV2.refl_rc hL 0 (-z) ω)]
    exact ⟨r, hrs, by have := Y_low (X := X) z ω r; linarith⟩
  · push Not at hk
    have h0 : Shared.tau 0 (-z) X k ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := by
      rw [tau_eq_hitG hL]; exact hitG_le_of (le_trans hk (AV2.refl_nonneg hL 0 (-z) ω 0))
    exact h0.trans bot_le

lemma ev5 (hzc : z ≤ c) (hk : 0 < k)
    (h : Shared.tau 0 (-z) X k ω = hitS (fun t => X t ω) c) :
    hitS (fun t => X t ω) c = ⊤ := by
  by_contra hne
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
  have hY := (hitG_eq_coe (AV2.refl_rc hL 0 (-z) ω) ((tau_eq_hitG hL z k ω).symm.trans
    (h.trans ht.symm))).1
  rw [Y_hitS hL hzc ω t ht.symm] at hY
  linarith

lemma EF_coe (u v : ℝ) (t : ℝ≥0) (ht : Shared.tau 0 (-z) X k ω = t) :
    Exit.exitFunctional 0 (-z) X k u v ω =
      Real.exp (-u * t - v * Shared.refl 0 (-z) X t ω) := by
  unfold Exit.exitFunctional
  rw [exitTau_eq, ht]
  rfl

lemma EF_top (u v : ℝ) (ht : Shared.tau 0 (-z) X k ω = ⊤) :
    Exit.exitFunctional 0 (-z) X k u v ω = 0 := by
  unfold Exit.exitFunctional
  rw [exitTau_eq, ht]

lemma evF (hzc : z ≤ c) (hz : 0 ≤ z) {u v : ℝ} (hv : 0 ≤ v)
    (h : Shared.tau 0 (-z) X k ω < hitS (fun t => X t ω) c) :
    Real.exp (-(v * c)) * wexp X u v 0 (Shared.tau 0 (-z) X k ω) ω ≤
        Exit.exitFunctional 0 (-z) X k u v ω ∧
      Exit.exitFunctional 0 (-z) X k u v ω ≤ wexp X u v 0 (Shared.tau 0 (-z) X k ω) ω := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
  rw [← ht] at h
  rw [← ht, EF_coe hL ω u v t ht.symm, wexp_coe]
  unfold Gp
  have hall := le_of_lt_hitS h
  have h1 := Y_up hzc ω t hall
  have h2 := Y_low (X := X) z ω t
  constructor
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  · apply Real.exp_le_exp.2
    nlinarith

lemma Y_eq_before (hz : 0 ≤ z) (t : ℝ≥0) (hall : ∀ r ≤ t, X r ω ≤ z) :
    Shared.refl 0 (-z) X t ω = z - X t ω :=
  le_antisymm (Y_up le_rfl ω t hall) (Y_low (X := X) z ω t)

lemma p2_eq (hz : 0 < z) (hzk : z < k) (t : ℝ≥0)
    (htT : (t : WithTop ℝ≥0) < hitS (fun t => X t ω) z)
    (h : Shared.tau 0 (-z) X k ω = t ∨ Exit.Tminus 0 X (z - k) ω = t) :
    Shared.tau 0 (-z) X k ω = t ∧ Exit.Tminus 0 X (z - k) ω = t := by
  have hall := le_of_lt_hitS htT
  have hYe : ∀ r ≤ t, Shared.refl 0 (-z) X r ω = z - X r ω := fun r hr =>
    Y_eq_before hL ω hz.le r fun r' hr' => hall r' (hr'.trans hr)
  rw [Tminus_eq_hitG hL (by linarith)] at h ⊢
  rw [tau_eq_hitG hL] at h ⊢
  have key : ∀ r ≤ t, (k ≤ Shared.refl 0 (-z) X r ω ↔ -(z - k) ≤ -X r ω) := by
    intro r hr
    rw [hYe r hr]
    constructor <;> intro h' <;> linarith
  have hrcY := AV2.refl_rc hL 0 (-z) ω
  have hrcX := negX_rc hL ω

  have transfer : ∀ (F G : ℝ≥0 → ℝ) (a b : ℝ), (∀ s, ContinuousWithinAt F (Ici s) s) →
      (∀ s, ContinuousWithinAt G (Ici s) s) → (∀ r ≤ t, (a ≤ F r ↔ b ≤ G r)) →
      hitG F a = t → hitG G b = t := by
    intro F G a b hF hG hiff hFt
    obtain ⟨hFa, -⟩ := hitG_eq_coe hF hFt
    apply wt_eq_of_iff
    intro s
    rw [hitG_le_iff hG, WithTop.coe_le_coe]
    constructor
    · rintro ⟨r, hrs, hr⟩
      rcases le_or_gt r t with hrt | hrt
      · have := hitG_le_of ((hiff r hrt).2 hr)
        rw [hFt, WithTop.coe_le_coe] at this
        exact this.trans hrs
      · exact hrt.le.trans hrs
    · intro hts
      exact ⟨t, hts, (hiff t le_rfl).1 hFa⟩
  rcases h with h | h
  · exact ⟨h, transfer _ _ _ _ hrcY hrcX key h⟩
  · exact ⟨transfer _ _ _ _ hrcX hrcY (fun r hr => (key r hr).symm) h, h⟩

lemma p2_ne (hz : 0 < z) (hzk : z < k)
    (h : Exit.Tminus 0 X (z - k) ω = hitS (fun t => X t ω) z) :
    hitS (fun t => X t ω) z = ⊤ := by
  by_contra hne
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
  obtain ⟨-, hge⟩ := hitS_eq_coe (hL.right_continuous ω) ht.symm
  rw [Tminus_eq_hitG hL (by linarith)] at h
  have := (hitG_eq_coe (negX_rc hL ω) (h.trans ht.symm)).1
  linarith

end Path

end Avram2004.EX.CSAND



set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.CSAND

open Avram2004.Markov92562e40 Avram2004.Canadized

lemma mset_lt {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    {σ ρ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hρ : IsStoppingTime 𝓕 ρ) :
    MeasurableSet {ω | σ ω < ρ ω} := by
  have h := (hρ.measurableSet_stopping_time_le hσ).compl
  have h2 := hσ.measurableSpace_le _ h
  convert h2 using 1
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]

lemma lint_split {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ≥0∞)
    (σ ρ : Ω → WithTop ℝ≥0) (hA : MeasurableSet {ω | σ ω < ρ ω})
    (hB : MeasurableSet {ω | ρ ω < σ ω}) (h0 : ∀ ω, σ ω = ρ ω → f ω = 0) :
    ∫⁻ ω, f ω ∂P = ∫⁻ ω in {ω | σ ω < ρ ω}, f ω ∂P + ∫⁻ ω in {ω | ρ ω < σ ω}, f ω ∂P := by
  rw [← lintegral_add_compl f hA]
  congr 1
  rw [← lintegral_indicator hA.compl, ← lintegral_indicator hB]
  congr 1
  funext ω
  simp only [Set.indicator, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]
  by_cases h2 : ρ ω < σ ω
  · rw [if_pos h2.le, if_pos h2]
  · rw [if_neg h2]
    by_cases h1 : ρ ω ≤ σ ω
    · rw [if_pos h1]; exact h0 ω (le_antisymm (not_lt.1 h2) h1)
    · rw [if_neg h1]

lemma EF_nonneg {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (z k u v : ℝ) (ω : Ω) :
    0 ≤ Exit.exitFunctional 0 (-z) X k u v ω := by
  unfold Exit.exitFunctional
  split
  · exact le_rfl
  · exact (Real.exp_pos _).le

lemma EF_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hL : Shared.IsSNLevy P X) (z k : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ω : Ω) :
    Exit.exitFunctional 0 (-z) X k u v ω ≤ 1 := by
  unfold Exit.exitFunctional
  split
  · exact zero_le_one
  · rename_i t _
    rw [exitRefl_eq]
    have h1 := AV2.refl_nonneg hL 0 (-z) ω t
    have h2 := t.coe_nonneg
    rw [Real.exp_le_one_iff]
    nlinarith

section F

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
  (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)

include hX in
lemma measurable_EF (z k u v : ℝ) :
    Measurable (fun ω => Exit.exitFunctional 0 (-z) X k u v ω) := by
  have hL := hX.isSNLevy
  have hτ := AV1.tau_isStoppingTime 𝓕 P X hX z k
  have hr : Measurable (fun p : ℝ≥0 × Ω => Shared.refl 0 (-z) X p.1 p.2) :=
    measurable_joint_of_rc (fun t ω => Shared.refl 0 (-z) X t ω)
      (fun t => (AV1.measurable_refl 𝓕 P X hX 0 (-z) t).mono (𝓕.le t) le_rfl)
      (fun ω t => AV2.refl_rc hL 0 (-z) ω t)
  have hj : Measurable (fun p : ℝ≥0 × Ω =>
      Real.exp (-u * (p.1 : ℝ) - v * Shared.refl 0 (-z) X p.1 p.2)) :=
    Real.measurable_exp.comp ((measurable_const.mul (measurable_coe_nnreal_real.comp
      measurable_fst)).sub (measurable_const.mul hr))
  have heq : (fun ω => Exit.exitFunctional 0 (-z) X k u v ω) = fun ω =>
      if Shared.tau 0 (-z) X k ω = ⊤ then 0 else
        Real.exp (-u * (finT (Shared.tau 0 (-z) X k) ω : ℝ) -
          v * Shared.refl 0 (-z) X (finT (Shared.tau 0 (-z) X k) ω) ω) := by
    funext ω
    unfold finT
    cases h : Shared.tau 0 (-z) X k ω with
    | top => rw [EF_top hL ω u v h]; simp
    | coe t => rw [EF_coe hL ω u v t h, if_neg WithTop.coe_ne_top, WithTop.untopD_coe]
  rw [heq]
  exact Measurable.ite (measurableSet_eq_top_of_st 𝓕 _ hτ) measurable_const
    (hj.comp ((measurable_finT 𝓕 _ hτ).prodMk measurable_id))

include hX in
lemma lint_PhiF (k u v : ℝ) : ∫⁻ ω, PhiF k u v (fun t => X t ω) ∂P =
    ∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω) ∂P := by
  have hL := hX.isSNLevy
  congr 1
  funext ω
  rw [PhiF_eq (good_path hL ω), exitFunctional_eq_Fp hL]

include hX in
lemma lint_EF_le_one (z k : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-z) X k u v ω) ∂P ≤ 1 := by
  have hL := hX.isSNLevy
  calc ∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-z) X k u v ω) ∂P
      ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂P := lintegral_mono fun ω => by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (EF_le_one hL z k hu hv ω)
    _ = 1 := by simp

include hX in
lemma lint_up {u a b : ℝ} (hu : 0 < u) (ha : a < 0) (hb : 0 < b) :
    ∫⁻ ω in {ω | hitS (fun t => X t ω) b < Exit.Tminus 0 X a ω},
        ENNReal.ofReal (Real.exp (-u * (finT (fun ω => hitS (fun t => X t ω) b) ω : ℝ))) ∂P =
      ENNReal.ofReal (WW P X u (0 - a) / WW P X u (b - a)) := by
  have hT := hitS_isStoppingTime 𝓕 P X hX b
  have hTm := S_Tminus_isStoppingTime 𝓕 P X hX 0 a
  obtain ⟨hint, hval⟩ := S_two_sided_up 𝓕 P X hX hu ha hb
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by
    simp only [Pi.zero_apply]
    split_ifs
    · exact discount_nonneg _ _
    · exact le_rfl), ← lintegral_indicator (mset_lt 𝓕 hT hTm)]
  apply lintegral_congr_ae
  filter_upwards [hitS_ae_Tplus 𝓕 P X hX hb] with ω hω
  simp only [Set.indicator, Set.mem_setOf_eq]
  rw [← hω]
  split_ifs with h
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
    show ENNReal.ofReal (Real.exp (-u * ((WithTop.untopD 0 (hitS (fun t => X t ω) b) : ℝ≥0) : ℝ))) = _
    rw [← ht, WithTop.untopD_coe]
    rfl
  · exact ENNReal.ofReal_zero.symm

include hX in
lemma lint_down {u v a b : ℝ} (hu : 0 < u) (hv0 : 0 ≤ v) (hvk : v < kap P X u) (ha : a < 0)
    (hb : 0 < b) :
    ∫⁻ ω in {ω | Exit.Tminus 0 X a ω < hitS (fun t => X t ω) b},
        ENNReal.ofReal (wexp X u v 0 (Exit.Tminus 0 X a ω) ω) ∂P =
      ENNReal.ofReal (Real.exp (v * a) * (ZZ P X u v (0 - a) -
        WW P X u (0 - a) * ZZ P X u v (b - a) / WW P X u (b - a))) := by
  have hT := hitS_isStoppingTime 𝓕 P X hX b
  have hTm := S_Tminus_isStoppingTime 𝓕 P X hX 0 a
  obtain ⟨hint, hval⟩ := S_two_sided_down 𝓕 P X hX hu hv0 hvk ha hb
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by
    simp only [Pi.zero_apply]
    split_ifs
    · exact wexp_nonneg _ _ _ _ _
    · exact le_rfl), ← lintegral_indicator (mset_lt 𝓕 hTm hT)]
  apply lintegral_congr_ae
  filter_upwards [hitS_ae_Tplus 𝓕 P X hX hb] with ω hω
  simp only [Set.indicator, Set.mem_setOf_eq]
  rw [← hω]
  split_ifs
  · rfl
  · exact ENNReal.ofReal_zero.symm

include hX in
lemma down_nonneg {u v a b : ℝ} (hu : 0 < u) (hv0 : 0 ≤ v) (hvk : v < kap P X u) (ha : a < 0)
    (hb : 0 < b) :
    0 ≤ Real.exp (v * a) * (ZZ P X u v (0 - a) -
        WW P X u (0 - a) * ZZ P X u v (b - a) / WW P X u (b - a)) := by
  rw [← (S_two_sided_down 𝓕 P X hX hu hv0 hvk ha hb).2]
  refine integral_nonneg fun ω => ?_
  simp only [Pi.zero_apply]
  split_ifs
  · exact wexp_nonneg _ _ _ _ _
  · exact le_rfl

include hX in
lemma up_nonneg {u a b : ℝ} (hu : 0 < u) (ha : a < 0) (hb : 0 < b) :
    0 ≤ WW P X u (0 - a) / WW P X u (b - a) := by
  rw [← (S_two_sided_up 𝓕 P X hX hu ha hb).2]
  refine integral_nonneg fun ω => ?_
  simp only [Pi.zero_apply]
  split_ifs
  · exact discount_nonneg _ _
  · exact le_rfl

include hX in

lemma up_le_laplace {u k h : ℝ} (hu : 0 < u) (hk : 0 < k) (hh : 0 < h) :
    WW P X u (0 - -k) / WW P X u (h - -k) ≤ Real.exp (-(kap P X u * (h - 0))) := by
  obtain ⟨hint, hval⟩ := S_two_sided_up 𝓕 P X hX hu (show -k < 0 by linarith) hh
  rw [← hval, ← S_up_laplace 𝓕 P X hX hu hh]
  refine integral_mono hint (integrable_discount_Tplus 𝓕 P X hX hu hh) fun ω => ?_
  dsimp only
  split_ifs
  · exact le_rfl
  · exact discount_nonneg _ _

end F

end Avram2004.EX.CSAND



set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.CSAND

open Avram2004.Markov92562e40 Avram2004.Canadized

section G

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
  (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)

include hX in
theorem part2 {z k u v : ℝ} (hz : 0 < z) (hzk : z < k) (hu : 0 < u) (hv0 : 0 ≤ v)
    (hvk : v < kap P X u) :
    ∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-z) X k u v ω) ∂P =
      ENNReal.ofReal (Real.exp (-(v * z))) *
        ENNReal.ofReal (Real.exp (v * (z - k)) * (ZZ P X u v (0 - (z - k)) -
          WW P X u (0 - (z - k)) * ZZ P X u v (z - (z - k)) / WW P X u (z - (z - k)))) +
      ENNReal.ofReal (WW P X u (0 - (z - k)) / WW P X u (z - (z - k))) *
        ∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω) ∂P := by
  have hL := hX.isSNLevy
  have hk : 0 < k := by linarith
  have hT : IsStoppingTime 𝓕 (fun ω => hitS (fun t => X t ω) z) := hitS_isStoppingTime 𝓕 P X hX z
  have hτ : IsStoppingTime 𝓕 (Shared.tau 0 (-z) X k) := AV1.tau_isStoppingTime 𝓕 P X hX z k
  have hTm : IsStoppingTime 𝓕 (Exit.Tminus 0 X (z - k)) :=
    S_Tminus_isStoppingTime 𝓕 P X hX 0 (z - k)
  have hS1 : {ω | Shared.tau 0 (-z) X k ω < hitS (fun t => X t ω) z} =
      {ω | Exit.Tminus 0 X (z - k) ω < hitS (fun t => X t ω) z} := by
    ext ω
    show Shared.tau 0 (-z) X k ω < hitS (fun t => X t ω) z ↔
      Exit.Tminus 0 X (z - k) ω < hitS (fun t => X t ω) z
    constructor
    · intro h
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
      have htT : (t : WithTop ℝ≥0) < hitS (fun t => X t ω) z := by rw [ht]; exact h
      rw [(p2_eq hL ω hz hzk t htT (Or.inl ht.symm)).2]; exact htT
    · intro h
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
      have htT : (t : WithTop ℝ≥0) < hitS (fun t => X t ω) z := by rw [ht]; exact h
      rw [(p2_eq hL ω hz hzk t htT (Or.inr ht.symm)).1]; exact htT
  have hS2 : {ω | hitS (fun t => X t ω) z < Shared.tau 0 (-z) X k ω} =
      {ω | hitS (fun t => X t ω) z < Exit.Tminus 0 X (z - k) ω} := by
    ext ω
    show hitS (fun t => X t ω) z < Shared.tau 0 (-z) X k ω ↔
      hitS (fun t => X t ω) z < Exit.Tminus 0 X (z - k) ω
    constructor
    · intro h
      by_contra hc
      rcases lt_or_eq_of_le (not_lt.1 hc) with hlt | heq
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
        have htT : (t : WithTop ℝ≥0) < hitS (fun t => X t ω) z := by rw [ht]; exact hlt
        have e := (p2_eq hL ω hz hzk t htT (Or.inr ht.symm)).1
        rw [e] at h
        exact lt_asymm h htT
      · have := p2_ne hL ω hz hzk heq
        rw [this] at h
        exact not_top_lt h
    · intro h
      by_contra hc
      rcases lt_or_eq_of_le (not_lt.1 hc) with hlt | heq
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
        have htT : (t : WithTop ℝ≥0) < hitS (fun t => X t ω) z := by rw [ht]; exact hlt
        have e := (p2_eq hL ω hz hzk t htT (Or.inl ht.symm)).2
        rw [e] at h
        exact lt_asymm h htT
      · have := ev5 hL ω (le_refl z) hk heq
        rw [this] at h
        exact not_top_lt h
  have hA := mset_lt 𝓕 hT hτ
  have hB := mset_lt 𝓕 hτ hT
  have hTmT := mset_lt 𝓕 hTm hT
  rw [lint_split P (fun ω => ENNReal.ofReal (Exit.exitFunctional 0 (-z) X k u v ω))
    (fun ω => hitS (fun t => X t ω) z) (Shared.tau 0 (-z) X k) hA hB (fun ω h => by
      have h1 := ev5 hL ω (le_refl z) hk h.symm
      have h2 : Shared.tau 0 (-z) X k ω = ⊤ := h.symm.trans h1
      show ENNReal.ofReal (Exit.exitFunctional 0 (-z) X k u v ω) = 0
      rw [EF_top hL ω u v h2, ENNReal.ofReal_zero])]
  beta_reduce
  rw [restart 𝓕 P X hX (le_refl z), lint_PhiF 𝓕 P X hX, hS2,
    lint_up 𝓕 P X hX hu (show z - k < 0 by linarith) hz, hS1]
  have hcongr : ∫⁻ ω in {ω | Exit.Tminus 0 X (z - k) ω < hitS (fun t => X t ω) z},
      ENNReal.ofReal (Exit.exitFunctional 0 (-z) X k u v ω) ∂P =
      ∫⁻ ω in {ω | Exit.Tminus 0 X (z - k) ω < hitS (fun t => X t ω) z},
        ENNReal.ofReal (Real.exp (-(v * z))) *
          ENNReal.ofReal (wexp X u v 0 (Exit.Tminus 0 X (z - k) ω) ω) ∂P := by
    refine setLIntegral_congr_fun hTmT fun ω h => ?_
    have h' : Exit.Tminus 0 X (z - k) ω < hitS (fun t => X t ω) z := h
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h')
    have htT : (t : WithTop ℝ≥0) < hitS (fun t => X t ω) z := by rw [ht]; exact h'
    have hτt := (p2_eq hL ω hz hzk t htT (Or.inr ht.symm)).1
    rw [EF_coe hL ω u v t hτt, ← ht, wexp_coe, Y_eq_before hL ω hz.le t (le_of_lt_hitS htT),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    unfold Gp
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hcongr, lintegral_const_mul _ (measurable_wexp_st 𝓕 P X hX u v _ hTm).ennreal_ofReal,
    lint_down 𝓕 P X hX hu hv0 hvk (show z - k < 0 by linarith) hz]
  ring

include hX in
theorem part1 {k u v ε : ℝ} (hε : 0 < ε) (hεk : ε < k) (hu : 0 < u) (hv0 : 0 ≤ v)
    (hvk : v < kap P X u) :
    ∃ A B : ℝ≥0∞,
      ∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω) ∂P =
        A * ∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω) ∂P + B ∧
      ENNReal.ofReal (WW P X u (0 - (ε - k)) / WW P X u (ε - (ε - k))) ≤ A ∧
      A ≤ ENNReal.ofReal (WW P X u (0 - -k) / WW P X u (ε - -k)) ∧
      ENNReal.ofReal (Real.exp (-(v * ε))) * ENNReal.ofReal (Real.exp (v * -k) *
        (ZZ P X u v (0 - -k) - WW P X u (0 - -k) * ZZ P X u v (ε - -k) / WW P X u (ε - -k))) ≤ B ∧
      B ≤ ENNReal.ofReal (Real.exp (v * (ε - k)) * (ZZ P X u v (0 - (ε - k)) -
        WW P X u (0 - (ε - k)) * ZZ P X u v (ε - (ε - k)) / WW P X u (ε - (ε - k)))) := by
  have hL := hX.isSNLevy
  have hk : 0 < k := by linarith
  have hT : IsStoppingTime 𝓕 (fun ω => hitS (fun t => X t ω) ε) := hitS_isStoppingTime 𝓕 P X hX ε
  have hτ : IsStoppingTime 𝓕 (Shared.tau 0 (-0) X k) := AV1.tau_isStoppingTime 𝓕 P X hX 0 k
  have hT1 : IsStoppingTime 𝓕 (Exit.Tminus 0 X (ε - k)) :=
    S_Tminus_isStoppingTime 𝓕 P X hX 0 (ε - k)
  have hT2 : IsStoppingTime 𝓕 (Exit.Tminus 0 X (-k)) := S_Tminus_isStoppingTime 𝓕 P X hX 0 (-k)
  have hA := mset_lt 𝓕 hT hτ
  have hB := mset_lt 𝓕 hτ hT
  have hW : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      Measurable (fun ω => ENNReal.ofReal (wexp X u v 0 (σ ω) ω)) :=
    fun σ hσ => (measurable_wexp_st 𝓕 P X hX u v σ hσ).ennreal_ofReal
  refine ⟨∫⁻ ω in {ω | hitS (fun t => X t ω) ε < Shared.tau 0 (-0) X k ω},
      ENNReal.ofReal (Real.exp (-u * (finT (fun ω => hitS (fun t => X t ω) ε) ω : ℝ))) ∂P,
    ∫⁻ ω in {ω | Shared.tau 0 (-0) X k ω < hitS (fun t => X t ω) ε},
      ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω) ∂P, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [lint_split P (fun ω => ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω))
      (fun ω => hitS (fun t => X t ω) ε) (Shared.tau 0 (-0) X k) hA hB (fun ω h => by
        have h1 := ev5 hL ω hε.le hk h.symm
        have h2 : Shared.tau 0 (-0) X k ω = ⊤ := h.symm.trans h1
        show ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω) = 0
        rw [EF_top hL ω u v h2, ENNReal.ofReal_zero])]
    beta_reduce
    rw [restart 𝓕 P X hX (z := 0) hε.le, lint_PhiF 𝓕 P X hX]
  · rw [← lint_up 𝓕 P X hX hu (show ε - k < 0 by linarith) hε]
    apply lintegral_mono_set
    intro ω h
    exact ev1 hL ω hε.le hεk hk h
  · rw [← lint_up 𝓕 P X hX hu (show -k < 0 by linarith) hε]
    apply lintegral_mono_set
    intro ω h
    exact ev2 hL ω le_rfl h
  · rw [← lint_down 𝓕 P X hX hu hv0 hvk (show -k < 0 by linarith) hε]
    have hle2 : ∀ ω, min (Shared.tau 0 (-0) X k ω) (hitS (fun t => X t ω) ε) ≤
        min (Exit.Tminus 0 X (-k) ω) (hitS (fun t => X t ω) ε) :=
      fun ω => min_le_min (ev4 hL ω le_rfl) le_rfl
    have heq2 : ∀ ω ∉ {ω | Shared.tau 0 (-0) X k ω < hitS (fun t => X t ω) ε},
        min (Shared.tau 0 (-0) X k ω) (hitS (fun t => X t ω) ε) =
          min (Exit.Tminus 0 X (-k) ω) (hitS (fun t => X t ω) ε) := by
      intro ω hω
      have h1 : hitS (fun t => X t ω) ε ≤ Shared.tau 0 (-0) X k ω := not_lt.1 hω
      rw [min_eq_right h1, min_eq_right (h1.trans (ev4 hL ω le_rfl))]
    calc _ = ENNReal.ofReal (Real.exp (-(v * ε))) *
          ∫⁻ ω in {ω | Exit.Tminus 0 X (-k) ω < hitS (fun t => X t ω) ε},
            ENNReal.ofReal (wexp X u v 0 (min (Exit.Tminus 0 X (-k) ω)
              (hitS (fun t => X t ω) ε)) ω) ∂P := by
          congr 1
          refine setLIntegral_congr_fun (mset_lt 𝓕 hT2 hT) fun ω h => ?_
          have h' : Exit.Tminus 0 X (-k) ω < hitS (fun t => X t ω) ε := h
          rw [min_eq_left h'.le]
      _ ≤ ENNReal.ofReal (Real.exp (-(v * ε))) *
          ∫⁻ ω in {ω | Shared.tau 0 (-0) X k ω < hitS (fun t => X t ω) ε},
            ENNReal.ofReal (wexp X u v 0 (min (Exit.Tminus 0 X (-k) ω)
              (hitS (fun t => X t ω) ε)) ω) ∂P := by
          refine mul_le_mul_of_nonneg_left ?_ (zero_le)
          apply lintegral_mono_set
          intro ω h
          exact lt_of_le_of_lt (ev4 hL ω le_rfl) h
      _ ≤ ENNReal.ofReal (Real.exp (-(v * ε))) *
          ∫⁻ ω in {ω | Shared.tau 0 (-0) X k ω < hitS (fun t => X t ω) ε},
            ENNReal.ofReal (wexp X u v 0 (min (Shared.tau 0 (-0) X k ω)
              (hitS (fun t => X t ω) ε)) ω) ∂P := by
          refine mul_le_mul_of_nonneg_left ?_ (zero_le)
          exact os_event 𝓕 P X hX hu hv0 hvk
            (fun ω => min (Shared.tau 0 (-0) X k ω) (hitS (fun t => X t ω) ε))
            (fun ω => min (Exit.Tminus 0 X (-k) ω) (hitS (fun t => X t ω) ε))
            (hτ.min hT) (hT2.min hT) hle2 hB heq2
      _ = ENNReal.ofReal (Real.exp (-(v * ε))) *
          ∫⁻ ω in {ω | Shared.tau 0 (-0) X k ω < hitS (fun t => X t ω) ε},
            ENNReal.ofReal (wexp X u v 0 (Shared.tau 0 (-0) X k ω) ω) ∂P := by
          congr 1
          refine setLIntegral_congr_fun hB fun ω h => ?_
          have h' : Shared.tau 0 (-0) X k ω < hitS (fun t => X t ω) ε := h
          rw [min_eq_left h'.le]
      _ = ∫⁻ ω in {ω | Shared.tau 0 (-0) X k ω < hitS (fun t => X t ω) ε},
            ENNReal.ofReal (Real.exp (-(v * ε))) *
              ENNReal.ofReal (wexp X u v 0 (Shared.tau 0 (-0) X k ω) ω) ∂P :=
          (lintegral_const_mul _ (hW _ hτ)).symm
      _ ≤ _ := by
          refine setLIntegral_mono' hB fun ω h => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (evF hL ω hε.le le_rfl hv0 h).1
  · rw [← lint_down 𝓕 P X hX hu hv0 hvk (show ε - k < 0 by linarith) hε]
    have hle1 : ∀ ω, min (Exit.Tminus 0 X (ε - k) ω) (hitS (fun t => X t ω) ε) ≤
        min (Shared.tau 0 (-0) X k ω) (hitS (fun t => X t ω) ε) := by
      intro ω
      by_cases h : Shared.tau 0 (-0) X k ω < hitS (fun t => X t ω) ε
      · exact min_le_min (ev3 hL ω hε.le hεk h) le_rfl
      · rw [min_eq_right (not_lt.1 h)]; exact min_le_right _ _
    have heq1 : ∀ ω ∉ {ω | Exit.Tminus 0 X (ε - k) ω < hitS (fun t => X t ω) ε},
        min (Exit.Tminus 0 X (ε - k) ω) (hitS (fun t => X t ω) ε) =
          min (Shared.tau 0 (-0) X k ω) (hitS (fun t => X t ω) ε) := by
      intro ω hω
      have h1 : hitS (fun t => X t ω) ε ≤ Exit.Tminus 0 X (ε - k) ω := not_lt.1 hω
      have h2 : hitS (fun t => X t ω) ε ≤ Shared.tau 0 (-0) X k ω := by
        by_contra h
        exact absurd (lt_of_le_of_lt (ev3 hL ω hε.le hεk (not_le.1 h)) (not_le.1 h))
          (not_lt.2 h1)
      rw [min_eq_right h1, min_eq_right h2]
    calc _ ≤ ∫⁻ ω in {ω | Shared.tau 0 (-0) X k ω < hitS (fun t => X t ω) ε},
            ENNReal.ofReal (wexp X u v 0 (Shared.tau 0 (-0) X k ω) ω) ∂P :=
          setLIntegral_mono' hB fun ω h =>
            ENNReal.ofReal_le_ofReal (evF hL ω hε.le le_rfl hv0 h).2
      _ = ∫⁻ ω in {ω | Shared.tau 0 (-0) X k ω < hitS (fun t => X t ω) ε},
            ENNReal.ofReal (wexp X u v 0 (min (Shared.tau 0 (-0) X k ω)
              (hitS (fun t => X t ω) ε)) ω) ∂P := by
          refine setLIntegral_congr_fun hB fun ω h => ?_
          have h' : Shared.tau 0 (-0) X k ω < hitS (fun t => X t ω) ε := h
          rw [min_eq_left h'.le]
      _ ≤ ∫⁻ ω in {ω | Exit.Tminus 0 X (ε - k) ω < hitS (fun t => X t ω) ε},
            ENNReal.ofReal (wexp X u v 0 (min (Shared.tau 0 (-0) X k ω)
              (hitS (fun t => X t ω) ε)) ω) ∂P := by
          apply lintegral_mono_set
          intro ω h
          exact lt_of_le_of_lt (ev3 hL ω hε.le hεk h) h
      _ ≤ ∫⁻ ω in {ω | Exit.Tminus 0 X (ε - k) ω < hitS (fun t => X t ω) ε},
            ENNReal.ofReal (wexp X u v 0 (min (Exit.Tminus 0 X (ε - k) ω)
              (hitS (fun t => X t ω) ε)) ω) ∂P :=
          os_event 𝓕 P X hX hu hv0 hvk
            (fun ω => min (Exit.Tminus 0 X (ε - k) ω) (hitS (fun t => X t ω) ε))
            (fun ω => min (Shared.tau 0 (-0) X k ω) (hitS (fun t => X t ω) ε))
            (hT1.min hT) (hτ.min hT) hle1 (mset_lt 𝓕 hT1 hT) heq1
      _ = _ := by
          refine setLIntegral_congr_fun (mset_lt 𝓕 hT1 hT) fun ω h => ?_
          have h' : Exit.Tminus 0 X (ε - k) ω < hitS (fun t => X t ω) ε := h
          rw [min_eq_left h'.le]

end G

end Avram2004.EX.CSAND



set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.CSAND

open Avram2004.Markov92562e40 Avram2004.Canadized

lemma slope_lim {φ : ℝ → ℝ} {d : ℝ} (h : HasDerivAt φ d 0) (h0 : φ 0 = 0) :
    Tendsto (fun t => t⁻¹ * φ t) (𝓝[>] 0) (𝓝 d) := by
  have := h.tendsto_slope_zero_right
  simpa only [zero_add, h0, sub_zero, smul_eq_mul] using this

lemma ratio_lim {φ ψ : ℝ → ℝ} {a b : ℝ} (hφ : HasDerivAt φ a 0) (hψ : HasDerivAt ψ b 0)
    (h0 : φ 0 = 0) (h1 : ψ 0 = 0) (hb : b ≠ 0) :
    Tendsto (fun t => φ t / ψ t) (𝓝[>] 0) (𝓝 (a / b)) := by
  have := (slope_lim hφ h0).div (slope_lim hψ h1) hb
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0:ℝ) < t := ht
  exact mul_div_mul_left _ _ (inv_ne_zero ht'.ne')

lemma squeeze_bounds {C a b la ha lb hb : ℝ} (hC0 : 0 ≤ C) (hCe : C = a * C + b)
    (h1 : la ≤ a) (h2 : a ≤ ha) (h3 : lb ≤ b) (h4 : b ≤ hb) (hha : ha < 1) :
    lb / (1 - la) ≤ C ∧ C ≤ hb / (1 - ha) := by
  have hb' : C * (1 - a) = b := by linarith
  constructor
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hC0 (sub_nonneg.2 h1)]
  · rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hC0 (sub_nonneg.2 h2)]

lemma limit_C {W Z : ℝ → ℝ} {k v W' Z' C : ℝ} (hk : 0 < k) (hWk : 0 < W k) (hW' : 0 < W')
    (hWd : HasDerivAt W W' k) (hZd : HasDerivAt Z Z' k)
    (hbd : ∀ ε, 0 < ε → ε < k →
      (Real.exp (-(v * ε)) * (Real.exp (v * -k) * (Z k - W k * Z (k + ε) / W (k + ε)))) /
          (1 - W (k - ε) / W k) ≤ C ∧
      C ≤ (Real.exp (v * (ε - k)) * (Z (k - ε) - W (k - ε) * Z k / W k)) /
          (1 - W k / W (k + ε))) :
    C = Real.exp (-(v * k)) * (Z k - W k * Z' / W') := by
  have hWk0 : W k ≠ 0 := hWk.ne'
  have hWm := HasDerivAt.comp_const_sub k 0 (by rwa [sub_zero] : HasDerivAt W W' (k - 0))
  have hZm := HasDerivAt.comp_const_sub k 0 (by rwa [sub_zero] : HasDerivAt Z Z' (k - 0))
  have hWp := HasDerivAt.comp_const_add k 0 (by rwa [add_zero] : HasDerivAt W W' (k + 0))
  have hZp := HasDerivAt.comp_const_add k 0 (by rwa [add_zero] : HasDerivAt Z Z' (k + 0))
  have hWp0 : W (k + 0) ≠ 0 := by rw [add_zero]; exact hWk0

  have hd1 : HasDerivAt (fun e => Real.exp (v * (e - k)) * (Z (k - e) - W (k - e) * Z k / W k))
      (Real.exp (-(v * k)) * (W' * Z k / W k - Z')) 0 := by
    have hE := (((hasDerivAt_id' (0:ℝ)).sub_const k).const_mul v).exp
    refine (hE.mul (hZm.sub ((hWm.mul_const (Z k)).div_const (W k)))).congr_deriv ?_
    simp only [Pi.sub_apply, sub_zero, zero_sub, mul_neg, mul_one]
    field_simp
    ring
  have hd2 : HasDerivAt (fun e => 1 - W k / W (k + e)) (W' / W k) 0 := by
    refine (((hasDerivAt_const (0:ℝ) (W k)).div hWp hWp0).const_sub 1).congr_deriv ?_
    simp only [add_zero]
    field_simp
    ring
  have hU := ratio_lim hd1 hd2 (by
      simp [mul_div_cancel_left₀ _ hWk0])
    (by simp only [add_zero]; rw [div_self hWk0, sub_self]) (div_ne_zero hW'.ne' hWk0)
  have hup : C ≤ Real.exp (-(v * k)) * (W' * Z k / W k - Z') / (W' / W k) := by
    refine ge_of_tendsto hU ?_
    filter_upwards [Ioo_mem_nhdsGT hk] with e he
    exact (hbd e he.1 he.2).2

  have hd3 : HasDerivAt (fun e => Real.exp (-(v * e)) *
      (Real.exp (v * -k) * (Z k - W k * Z (k + e) / W (k + e))))
      (Real.exp (-(v * k)) * (W' * Z k / W k - Z')) 0 := by
    have hE := (((hasDerivAt_id' (0:ℝ)).const_mul v).neg).exp
    refine (hE.mul ((((hZp.const_mul (W k)).div hWp hWp0).const_sub (Z k)).const_mul
      (Real.exp (v * -k)))).congr_deriv ?_
    simp only [Pi.div_apply, Pi.neg_apply, add_zero, mul_zero, neg_zero, Real.exp_zero, mul_neg, mul_one]
    field_simp
    ring
  have hd4 : HasDerivAt (fun e => 1 - W (k - e) / W k) (W' / W k) 0 := by
    refine ((hWm.div_const (W k)).const_sub 1).congr_deriv ?_
    ring
  have hL := ratio_lim hd3 hd4 (by
      simp [mul_div_cancel_left₀ _ hWk0])
    (by simp only [sub_zero]; rw [div_self hWk0, sub_self]) (div_ne_zero hW'.ne' hWk0)
  have hlo : Real.exp (-(v * k)) * (W' * Z k / W k - Z') / (W' / W k) ≤ C := by
    refine le_of_tendsto hL ?_
    filter_upwards [Ioo_mem_nhdsGT hk] with e he
    exact (hbd e he.1 he.2).1
  rw [le_antisymm hup hlo]
  field_simp

lemma EF_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hL : Shared.IsSNLevy P X) (s x k u v : ℝ) (ω : Ω) :
    Exit.exitFunctional s x X k u v ω = Exit.exitFunctional 0 (-(s - x)) X k u v ω := by
  have hr : ∀ t, Exit.refl s x X t ω = Exit.refl 0 (-(s - x)) X t ω := by
    intro t
    rw [exitRefl_eq, exitRefl_eq, refl_sx hL s x t ω, refl_sx hL 0 (-(s - x)) t ω,
      show (0:ℝ) - -(s - x) = s - x by ring]
  have htau : Exit.tau s x X k ω = Exit.tau 0 (-(s - x)) X k ω := by
    unfold Exit.tau
    simp only [hr]
  unfold Exit.exitFunctional
  rw [htau]
  split
  · rfl
  · rw [hr]

lemma WW_eq_zero' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) {u : ℝ}
    (hu : 0 ≤ u) {x : ℝ} (hx : x ≤ 0) : WW P X u x = 0 := by
  show Shared.scaleFunExt (Shared.tilt P X 0) u x = 0
  rw [Shared.scaleFunExt, if_pos hu]
  exact (Avram2004.H48e.scaleFun_props _ _).2 x hx

section H

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
  (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)

include hX in
lemma ZZ_hasDeriv (hS : Shared.Standing P X) {u v k : ℝ} (hu : 0 < u) (hk : 0 < k) :
    HasDerivAt (ZZ P X u v) (v * ZZ P X u v k + (u - Shared.psi P X v) * WW P X u k) k := by
  have hmono := S_W_mono 𝓕 P X hX hu
  have hWd := (S_W_diff 𝓕 P X hX hS hu hk).hasDerivAt
  have hfc : Continuous (fun y : ℝ => Real.exp (-(v * y))) := by fun_prop
  have hI : HasDerivAt (fun x => ∫ y in (0:ℝ)..x, Real.exp (-(v * y)) * WW P X u y)
      (Real.exp (-(v * k)) * WW P X u k) k :=
    intervalIntegral.integral_hasDerivAt_right
      ((hmono.intervalIntegrable).continuousOn_mul hfc.continuousOn)
      ((hfc.measurable.mul hmono.measurable).stronglyMeasurable.stronglyMeasurableAtFilter)
      (hfc.continuousAt.mul hWd.continuousAt)
  have hZeq : ZZ P X u v = fun x => Real.exp (v * x) *
      (1 + (u - Shared.psi P X v) * ∫ y in (0:ℝ)..x, Real.exp (-(v * y)) * WW P X u y) := by
    funext x; rfl
  have hE := ((hasDerivAt_id' k).const_mul v).exp
  rw [hZeq]
  refine (hE.mul ((hI.const_mul (u - Shared.psi P X v)).const_add 1)).congr_deriv ?_
  have he : Real.exp (v * k) * Real.exp (-(v * k)) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination ((u - Shared.psi P X v) * WW P X u k) * he

include hX in
lemma Wderiv_pos (hS : Shared.Standing P X) {u k : ℝ} (hu : 0 < u) (hk : 0 < k) :
    0 < deriv (WW P X u) k := by
  have hWpos : ∀ x, 0 < x → 0 < WW P X u x := fun x hx => S_W_pos 𝓕 P X hX hu hx
  have hWd := (S_W_diff 𝓕 P X hX hS hu hk).hasDerivAt
  have hΦ := kap_pos 𝓕 P X hX hu
  have hlim := hWd.tendsto_slope_zero_right
  have hge : kap P X u * WW P X u k ≤ deriv (WW P X u) k := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : (0:ℝ) < h := hh
    have h1 := up_le_laplace 𝓕 P X hX hu hk hh'
    rw [show (0:ℝ) - -k = k by ring, show h - -k = k + h by ring, sub_zero] at h1
    have hWkh := hWpos (k + h) (by linarith)
    have hWk := hWpos k hk
    rw [div_le_iff₀ hWkh] at h1
    have he : Real.exp (-(kap P X u * h)) * Real.exp (kap P X u * h) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : WW P X u k * Real.exp (kap P X u * h) ≤ WW P X u (k + h) := by
      calc WW P X u k * Real.exp (kap P X u * h)
          ≤ Real.exp (-(kap P X u * h)) * WW P X u (k + h) * Real.exp (kap P X u * h) := by
            gcongr
        _ = WW P X u (k + h) * (Real.exp (-(kap P X u * h)) * Real.exp (kap P X u * h)) := by
            ring
        _ = WW P X u (k + h) := by rw [he, mul_one]
    have h3 : 1 + kap P X u * h ≤ Real.exp (kap P X u * h) := by
      linarith [Real.add_one_le_exp (kap P X u * h)]
    rw [smul_eq_mul, le_inv_mul_iff₀ hh']
    nlinarith [mul_le_mul_of_nonneg_left h3 hWk.le]
  exact lt_of_lt_of_le (mul_pos hΦ (hWpos k hk)) hge

include hX in
theorem C_eq (hS : Shared.Standing P X) {k u v : ℝ} (hk : 0 < k) (hu : 0 < u) (hv0 : 0 ≤ v)
    (hvk : v < kap P X u) :
    (∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω) ∂P).toReal =
      Real.exp (-(v * k)) * (ZZ P X u v k - WW P X u k *
        (v * ZZ P X u v k + (u - Shared.psi P X v) * WW P X u k) / deriv (WW P X u) k) := by
  have hC1 := lint_EF_le_one 𝓕 P X hX 0 k hu.le hv0
  have hCtop : (∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω) ∂P) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hC1
  have hΦ := kap_pos 𝓕 P X hX hu
  refine limit_C hk (S_W_pos 𝓕 P X hX hu hk) (Wderiv_pos 𝓕 P X hX hS hu hk)
    (S_W_diff 𝓕 P X hX hS hu hk).hasDerivAt (ZZ_hasDeriv 𝓕 P X hX hS hu hk) ?_
  intro ε hε hεk
  obtain ⟨A, B, hCe, hA1, hA2, hB1, hB2⟩ := part1 𝓕 P X hX hε hεk hu hv0 hvk
  have hAtop : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA2
  have hBtop : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB2
  have hCr : (∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω) ∂P).toReal =
      A.toReal * (∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω) ∂P).toReal +
        B.toReal := by
    conv_lhs => rw [hCe]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hAtop hCtop) hBtop, ENNReal.toReal_mul]
  have hha : WW P X u (0 - -k) / WW P X u (ε - -k) < 1 := by
    refine (up_le_laplace 𝓕 P X hX hu hk hε).trans_lt ?_
    have : 0 < kap P X u * (ε - 0) := by rw [sub_zero]; exact mul_pos hΦ hε
    exact Real.exp_lt_one_iff.2 (by linarith)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at hB1
  have sq := squeeze_bounds ENNReal.toReal_nonneg hCr
    ((ENNReal.ofReal_le_iff_le_toReal hAtop).1 hA1)
    (ENNReal.toReal_le_of_le_ofReal (up_nonneg 𝓕 P X hX hu (by linarith) hε) hA2)
    ((ENNReal.ofReal_le_iff_le_toReal hBtop).1 hB1)
    (ENNReal.toReal_le_of_le_ofReal (down_nonneg 𝓕 P X hX hu hv0 hvk (by linarith) hε) hB2) hha
  rw [show (0:ℝ) - (ε - k) = k - ε by ring, show ε - (ε - k) = k by ring,
    show (0:ℝ) - -k = k by ring, show ε - -k = k + ε by ring] at sq
  exact sq

end H

end Avram2004.EX.CSAND



set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.CSAND

open Avram2004.Markov92562e40 Avram2004.Canadized

theorem S_C_region_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {s x k u v : ℝ} (hxs : x ≤ s) (hk : 0 < k) (hu : 0 < u)
    (hv0 : 0 ≤ v) (hvk : v < kap P X u) :
    Integrable (Exit.exitFunctional s x X k u v) P ∧
    ∫ ω, Exit.exitFunctional s x X k u v ω ∂P = RHSu P X u v k (s - x) := by
  have hL := hX.isSNLevy
  have hshift : Exit.exitFunctional s x X k u v =
      fun ω => Exit.exitFunctional 0 (-(s - x)) X k u v ω :=
    funext fun ω => EF_shift hL s x k u v ω
  have hz0 : 0 ≤ s - x := by linarith
  have hmeas := measurable_EF 𝓕 P X hX (s - x) k u v
  have hint : Integrable (fun ω => Exit.exitFunctional 0 (-(s - x)) X k u v ω) P :=
    Integrable.mono' (integrable_const (1:ℝ)) hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (EF_nonneg X (s - x) k u v ω)]
        exact EF_le_one hL (s - x) k hu.le hv0 ω)
  refine ⟨hshift ▸ hint, ?_⟩
  rw [hshift, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω => EF_nonneg X (s - x) k u v ω) hmeas.aestronglyMeasurable]
  have hCtop : (∫⁻ ω, ENNReal.ofReal (Exit.exitFunctional 0 (-0) X k u v ω) ∂P) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (lint_EF_le_one 𝓕 P X hX 0 k hu.le hv0)
  have hWk := S_W_pos 𝓕 P X hX hu hk
  have hW' := Wderiv_pos 𝓕 P X hX hS hu hk
  rcases eq_or_lt_of_le hz0 with hzero | hzpos
  ·
    rw [← hzero, C_eq 𝓕 P X hX hS hk hu hv0 hvk]
    unfold RHSu
    rw [sub_zero]
  rcases lt_or_ge (s - x) k with hzk | hzk
  ·
    rw [part2 𝓕 P X hX hzpos hzk hu hv0 hvk,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCtop),
      ENNReal.toReal_mul, ENNReal.toReal_mul, C_eq 𝓕 P X hX hS hk hu hv0 hvk,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (down_nonneg 𝓕 P X hX hu hv0 hvk (by linarith) hzpos),
      ENNReal.toReal_ofReal (up_nonneg 𝓕 P X hX hu (by linarith) hzpos)]
    rw [show (0:ℝ) - (s - x - k) = k - (s - x) by ring, show s - x - (s - x - k) = k by ring]
    unfold RHSu
    have hexp : Real.exp (-(v * (s - x))) * Real.exp (v * (s - x - k)) =
        Real.exp (-(v * k)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← mul_assoc, hexp]
    field_simp
    ring
  ·
    have hEF : ∀ ω, Exit.exitFunctional 0 (-(s - x)) X k u v ω = Real.exp (-(v * (s - x))) := by
      intro ω
      have hr := AsmCR.refl_at_zero (s - x) hz0 X ω (hL.start_zero ω)
      have hτ : Shared.tau 0 (-(s - x)) X k ω = ((0:ℝ≥0) : WithTop ℝ≥0) := by
        rw [tau_eq_hitG hL]
        exact le_antisymm (hitG_le_of (by rw [hr]; exact hzk)) bot_le
      rw [EF_coe hL ω u v 0 hτ, hr]
      congr 1
      simp
    simp only [hEF, lintegral_const, measure_univ, mul_one]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have hI : ∫ y in (0:ℝ)..(k - (s - x)), Real.exp (-(v * y)) * WW P X u y = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
      · simp
      intro y hy
      have hy0 : y ≤ 0 := by
        rw [Set.mem_uIcc] at hy
        rcases hy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      show Real.exp (-(v * y)) * WW P X u y = 0
      rw [WW_eq_zero' P X hu.le hy0, mul_zero]
    have hZ : ZZ P X u v (k - (s - x)) = Real.exp (v * (k - (s - x))) := by
      unfold ZZ; rw [hI]; ring
    unfold RHSu
    rw [hZ, WW_eq_zero' P X hu.le (by linarith), zero_mul, zero_div, sub_zero, ← Real.exp_add]
    congr 1
    ring


end Avram2004.EX.CSAND

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {s x k u v : ℝ} (hxs : x ≤ s) (hk : 0 < k) (hu : 0 < u)
    (hv0 : 0 ≤ v) (hvk : v < kap P X u) :
    Integrable (Exit.exitFunctional s x X k u v) P ∧
    ∫ ω, Exit.exitFunctional s x X k u v ω ∂P = RHSu P X u v k (s - x) :=
  @Avram2004.EX.CSAND.S_C_region_pf Ω m 𝓕 P _ X hX hS s x k u v hxs hk hu hv0 hvk
