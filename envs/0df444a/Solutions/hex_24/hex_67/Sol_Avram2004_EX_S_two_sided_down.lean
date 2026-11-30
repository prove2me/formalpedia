-- Prove2me | solution 1 for Avram2004.EX.S_two_sided_down
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:09.501785+00:00
-- url     : https://prove2.me/submissions/3f9aa350-bf57-4f2a-9fb4-d9ea2aa6c645

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
import Theorems.hex_b5.hex_f6.Thm_Avram2004_EX_S_Tminus_isStoppingTime
import Theorems.hex_cf.hex_a2.Thm_Avram2004_EX_S_Tminus_le
import Theorems.hex_53.hex_3d.Thm_Avram2004_EX_S_duality
import Theorems.hex_e4.hex_ac.Thm_Avram2004_EX_S_up_laplace

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.EXIT

open Avram2004.Markov92562e40

lemma lt_iInf_closed (c : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt c (Ici t) t) (h0 : 0 < c 0)
    (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < ⨅ s ∈ {s : ℝ≥0 | 0 < s ∧ c s ≤ 0}, (s : WithTop ℝ≥0) ↔
      ∀ u ∈ Icc 0 t, 0 < c u := by
  constructor
  · intro h u hu
    by_contra hcon
    push Not at hcon
    rcases eq_or_lt_of_le hu.1 with h0' | hpos
    · rw [← h0'] at hcon; linarith
    · have : (⨅ s ∈ {s : ℝ≥0 | 0 < s ∧ c s ≤ 0}, (s : WithTop ℝ≥0)) ≤ u :=
        iInf₂_le u ⟨hpos, hcon⟩
      exact absurd (h.trans_le this) (not_lt.2 (WithTop.coe_le_coe.2 hu.2))
  · intro h
    have hct : 0 < c t := h t ⟨zero_le, le_rfl⟩
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hrc t) (c t) hct
    have key : ∀ s, 0 < s → c s ≤ 0 → t + δ.toNNReal ≤ s := by
      intro s hs hcs
      by_contra hlt
      push Not at hlt
      by_cases hst : s ≤ t
      · exact absurd (h s ⟨zero_le, hst⟩) (not_lt.2 hcs)
      · push Not at hst
        have h1 : (t : ℝ) ≤ s := by exact_mod_cast hst.le
        have h2 : (s : ℝ) < t + δ := by
          have := NNReal.coe_lt_coe.2 hlt
          rwa [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at this
        have hd : dist s t < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]; linarith
        have := hδ' (show s ∈ Ici t from hst.le) hd
        rw [Real.dist_eq, abs_lt] at this; linarith
    have hle : ((t + δ.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤
        ⨅ s ∈ {s : ℝ≥0 | 0 < s ∧ c s ≤ 0}, (s : WithTop ℝ≥0) :=
      le_iInf₂ fun s hs => WithTop.coe_le_coe.2 (key s hs.1 hs.2)
    exact lt_of_lt_of_le
      (WithTop.coe_lt_coe.2 (lt_add_of_pos_right t (Real.toNNReal_pos.2 hδ))) hle

lemma lt_Tminus_iff {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (ω : Ω)
    (hrc : ∀ t, ContinuousWithinAt (fun r => X r ω) (Ici t) t) (h0 : X 0 ω = 0)
    {x a : ℝ} (hxa : a < x) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < Exit.Tminus x X a ω ↔ ∀ u ∈ Icc 0 t, a < x + X u ω := by
  have heq : Exit.Tminus x X a ω =
      ⨅ s ∈ {s : ℝ≥0 | 0 < s ∧ (x + X s ω - a) ≤ 0}, (s : WithTop ℝ≥0) := by
    unfold Exit.Tminus; simp only [sub_nonpos]
  rw [heq, lt_iInf_closed (fun s => x + X s ω - a)
    (fun s => (continuousWithinAt_const.add (hrc s)).sub continuousWithinAt_const)
    (by simp only [h0]; linarith) t]
  simp only [sub_pos]

noncomputable def infQ (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := ⨅ r : ℚ, f (min s (r : ℝ).toNNReal)

lemma measurable_infQ (s : ℝ≥0) : Measurable (fun f : ℝ≥0 → ℝ => infQ f s) :=
  Measurable.iInf fun _ => measurable_pi_apply _

lemma infQ_le (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t) (s : ℝ≥0)
    (hb : BddBelow (f '' Icc 0 s)) {u : ℝ≥0} (hu : u ∈ Icc 0 s) : infQ f s ≤ f u := by
  have hbdd : BddBelow (range fun r : ℚ => f (min s ((r : ℝ).toNNReal))) :=
    hb.mono (by rintro _ ⟨r, rfl⟩; exact ⟨_, ⟨zero_le, min_le_left _ _⟩, rfl⟩)
  rcases eq_or_lt_of_le hu.2 with hus | hus
  · obtain ⟨r, hr⟩ := exists_rat_gt (s : ℝ)
    have hsr : s ≤ (r : ℝ).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal']; exact le_max_of_le_left hr.le
    have := ciInf_le hbdd r
    simp only [min_eq_left hsr] at this
    rw [hus]; exact this
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hrc u) ε hε
    have h1 : (u : ℝ) < min (s : ℝ) (u + δ) := lt_min (by exact_mod_cast hus) (by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h1
    have hr0 : (0 : ℝ) ≤ r := le_trans u.coe_nonneg hr1.le
    have hre : (((r : ℝ).toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr0
    have hrs : (r : ℝ).toNNReal ≤ s := by
      rw [← NNReal.coe_le_coe, hre]; exact (hr2.trans_le (min_le_left _ _)).le
    have hur : u ≤ (r : ℝ).toNNReal := by rw [← NNReal.coe_le_coe, hre]; exact hr1.le
    have hd : dist ((r : ℝ).toNNReal) u < δ := by
      rw [NNReal.dist_eq, hre, abs_of_nonneg (by linarith)]
      linarith [hr2.trans_le (min_le_right _ _)]
    have := hδ' (show (r : ℝ).toNNReal ∈ Ici u from hur) hd
    rw [Real.dist_eq, abs_lt] at this
    have h2 := ciInf_le hbdd r
    simp only [min_eq_right hrs] at h2
    unfold infQ; linarith

lemma gap (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hls : ∀ s : ℝ≥0, 0 < s → ∀ c, c < f s → ∀ᶠ u in 𝓝[<] s, c < f u) (y : ℝ) (s : ℝ≥0)
    (h : ∀ u ∈ Icc 0 s, 0 < y + f u) : ∃ ε > 0, ∀ u ∈ Icc 0 s, ε ≤ y + f u := by
  have hl : ∀ t : ℝ≥0, 0 < t → ∀ c, (fun u => -(y + f u)) t < c →
      ∀ᶠ u in 𝓝[<] t, (fun u => -(y + f u)) u < c := by
    intro t ht c hc
    have hc' : -(y + f t) < c := hc
    exact (hls t ht (-c - y) (by linarith)).mono fun u hu => by show -(y + f u) < c; linarith
  obtain ⟨ε, hε, hg⟩ := Avram2004.Canadized.AV1.uniform_gap (fun u => -(y + f u))
    (fun t => (continuousWithinAt_const.add (hrc t)).neg) hl 0 isCompact_Icc
    (fun u hu => by have := h u hu; show -(y + f u) < 0; linarith)
  exact ⟨ε, hε, fun u hu => by have : -(y + f u) ≤ 0 - ε := hg u hu; linarith⟩

lemma infQ_pos_iff (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hls : ∀ s : ℝ≥0, 0 < s → ∀ c, c < f s → ∀ᶠ u in 𝓝[<] s, c < f u) (y : ℝ) (s : ℝ≥0)
    (hb : BddBelow (f '' Icc 0 s)) :
    (∀ u ∈ Icc 0 s, 0 < y + f u) ↔ 0 < y + infQ f s := by
  constructor
  · intro h
    obtain ⟨ε, hε, hg⟩ := gap f hrc hls y s h
    have : ε - y ≤ infQ f s := le_ciInf fun r => by
      have := hg _ ⟨zero_le, min_le_left s ((r : ℝ).toNNReal)⟩; linarith
    linarith
  · intro h u hu
    have := infQ_le f hrc s hb hu; linarith

lemma sInf_pos_iff (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hls : ∀ s : ℝ≥0, 0 < s → ∀ c, c < f s → ∀ᶠ u in 𝓝[<] s, c < f u) (y : ℝ) (s : ℝ≥0)
    (hb : BddBelow (f '' Icc 0 s)) :
    (∀ u ∈ Icc 0 s, 0 < y + f u) ↔ 0 < y + sInf (f '' Icc 0 s) := by
  constructor
  · intro h
    obtain ⟨ε, hε, hg⟩ := gap f hrc hls y s h
    have : ε - y ≤ sInf (f '' Icc 0 s) :=
      le_csInf ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
        (by rintro _ ⟨u, hu, rfl⟩; have := hg u hu; linarith)
    linarith
  · intro h u hu
    have := csInf_le hb ⟨u, hu, rfl⟩; linarith

section paths
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

lemma X_ls (hX : Shared.IsSNLevy P X) (ω : Ω) (s : ℝ≥0) (hs : 0 < s) (c : ℝ)
    (hc : c < X s ω) : ∀ᶠ u in 𝓝[<] s, c < X u ω := by
  obtain ⟨l, hl⟩ := hX.left_limits ω s hs
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hjump : X s ω ≤ l := by
    have := hX.no_positive_jumps ω s hs
    rwa [leftLim_eq_of_tendsto hl] at this
  exact hl.eventually_const_lt (by linarith)

lemma X_bdd (hX : Shared.IsSNLevy P X) (ω : Ω) (s : ℝ≥0) :
    BddBelow ((fun u => X u ω) '' Icc 0 s) := by
  obtain ⟨B, hB⟩ := Avram2004.Canadized.PathCR.cadlag_bdd (fun u => X u ω)
    (hX.right_continuous ω) (hX.left_limits ω) (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) s))
  refine ⟨-B, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have := hB u hu
  linarith [neg_abs_le (X u ω)]

lemma post_rc (hX : Shared.IsSNLevy P X) (d : ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    ContinuousWithinAt (postPath X d ω) (Ici t) t := by
  unfold postPath
  have h1 : ContinuousWithinAt (fun u : ℝ≥0 => d + u) (Ici t) t :=
    (continuous_const.add continuous_id).continuousWithinAt
  have h2 := (hX.right_continuous ω (d + t)).comp h1
    (fun u hu => by simp only [mem_Ici] at hu ⊢; exact (add_le_add_iff_left d).2 hu)
  exact h2.sub continuousWithinAt_const

lemma post_ls (hX : Shared.IsSNLevy P X) (d : ℝ≥0) (ω : Ω) (s : ℝ≥0) (hs : 0 < s) (c : ℝ)
    (hc : c < postPath X d ω s) : ∀ᶠ u in 𝓝[<] s, c < postPath X d ω u := by
  unfold postPath at *
  have hds : 0 < d + s := lt_of_lt_of_le hs le_add_self
  have h1 := X_ls hX ω (d + s) hds (c + X d ω) (by linarith)
  have ht : Tendsto (fun u : ℝ≥0 => d + u) (𝓝[<] s) (𝓝[<] (d + s)) :=
    ((continuous_const.add continuous_id).continuousWithinAt).tendsto_nhdsWithin
      (fun u hu => by simp only [mem_Iio] at hu ⊢; show d + u < d + s; exact (add_lt_add_iff_left d).2 hu)
  exact (ht.eventually h1).mono fun u hu => by linarith

lemma post_bdd (hX : Shared.IsSNLevy P X) (d : ℝ≥0) (ω : Ω) (s : ℝ≥0) :
    BddBelow (postPath X d ω '' Icc 0 s) := by
  obtain ⟨B, hB⟩ := Avram2004.Canadized.PathCR.cadlag_bdd (fun u => X u ω)
    (hX.right_continuous ω) (hX.left_limits ω)
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) (d + s)))
  refine ⟨-B - X d ω, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have := hB (d + u) ⟨zero_le, (add_le_add_iff_left d).2 hu.2⟩
  unfold postPath
  linarith [neg_abs_le (X (d + u) ω)]

end paths

open Classical in

noncomputable def Sup' {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  if ∃ t, c < X t ω then ((Markov92562e40.pass X c ω : ℝ≥0) : WithTop ℝ≥0) else ⊤

lemma Sup'_lt_iff {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) (t : ℝ≥0) :
    Sup' X c ω < t ↔ ∃ s, s < t ∧ c < X s ω := by
  unfold Sup'
  split_ifs with h
  · rw [WithTop.coe_lt_coe]; unfold Markov92562e40.pass
    constructor
    · intro hlt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt h hlt
      exact ⟨s, hst, hs⟩
    · rintro ⟨s, hst, hs⟩
      exact csInf_lt_of_lt (OrderBot.bddBelow _) hs hst
  · simp only [not_top_lt, false_iff]
    rintro ⟨s, -, hs⟩; exact h ⟨s, hs⟩

lemma Sup'_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (c : ℝ) :
    IsStoppingTime 𝓕 (Sup' X c) := by
  have := hX.right_continuous_filtration
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t => ?_
  have heq : {ω | Sup' X c ω < t} =
      ⋃ q : ℚ, {ω | Real.toNNReal q < t ∧ c < X (Real.toNNReal q) ω} := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, Sup'_lt_iff]
    constructor
    · intro h; exact exists_rat_hit _ (hX.isSNLevy.right_continuous ω) h
    · rintro ⟨q, hq, hq'⟩; exact ⟨_, hq, hq'⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => ?_
  by_cases h : Real.toNNReal q < t
  · have hm : MeasurableSet[𝓕 (Real.toNNReal q)] (X (Real.toNNReal q) ⁻¹' Ioi c) :=
      (hX.adapted _) measurableSet_Ioi
    convert 𝓕.mono h.le _ hm using 1
    ext ω; simp [h]
  · simp [h]

lemma Sup'_creep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {c : ℝ} (hc : 0 ≤ c) (ω : Ω) (t : ℝ≥0)
    (ht : Sup' X c ω = t) : X t ω = c := by
  unfold Sup' at ht
  split_ifs at ht with h
  · have := WithTop.coe_injective ht
    rw [← this]
    exact creep_path (fun r => X r ω) (hX.right_continuous ω) (hX.left_limits ω)
      (hX.no_positive_jumps ω) (hX.start_zero ω) hc h
  · exact absurd ht WithTop.top_ne_coe

lemma lt_Sup' {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) < Sup' X c ω) : X t ω ≤ c := by
  by_contra h
  push Not at h
  have : Sup' X c ω ≤ t := by
    unfold Sup'
    rw [if_pos ⟨t, h⟩]
    exact WithTop.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) h)
  exact absurd ht (not_lt.2 this)

lemma Sup'_le_of {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) (t : ℝ≥0)
    (h : c < X t ω) : Sup' X c ω ≤ t := by
  unfold Sup'
  rw [if_pos ⟨t, h⟩]
  exact WithTop.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) h)

lemma measurable_X_stopAt {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    Measurable[𝓕 t] (fun ω => X (Shared.stopAt t (τ ω)) ω) := by
  have hXL := hX.isSNLevy
  set σ : Ω → ℝ≥0 := fun ω => Shared.stopAt t (τ ω) with hσdef
  have hσ : Measurable[𝓕 t] σ := sm_measurable_stopAt 𝓕 τ hτ t
  have hσt : ∀ ω, σ ω ≤ t := fun ω => Canadized.AV2.stopAt_le t (τ ω)
  let g : ℕ → ℝ≥0 → ℝ≥0 := fun n s => min (Canadized.AV2.grid n ⌈s * 2 ^ n⌉₊) t
  have hmeas : ∀ n, Measurable[𝓕 t] (fun ω => X (g n (σ ω)) ω) := by
    intro n
    have hk : Measurable[𝓕 t] (fun ω => ⌈σ ω * 2 ^ n⌉₊) :=
      Nat.measurable_ceil.comp (hσ.mul_const _)
    have hH : ∀ j : ℕ, Measurable[𝓕 t]
        (fun ω => X (min (Canadized.AV2.grid n j) t) ω) := fun j =>
      (hX.adapted _).mono (𝓕.mono (min_le_right _ _)) le_rfl
    intro S hS
    have : (fun ω => X (g n (σ ω)) ω) ⁻¹' S =
        ⋃ j : ℕ, (fun ω => ⌈σ ω * 2 ^ n⌉₊) ⁻¹' {j} ∩
          (fun ω => X (min (Canadized.AV2.grid n j) t) ω) ⁻¹' S := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, g]
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨j, hj, h⟩; rw [hj]; exact h
    rw [this]
    exact MeasurableSet.iUnion fun j => (hk (measurableSet_singleton j)).inter (hH j hS)
  have hlim : ∀ ω, Tendsto (fun n => X (g n (σ ω)) ω) atTop (𝓝 (X (σ ω) ω)) := by
    intro ω
    have h1 := Canadized.AV2.grid_tendsto (σ ω)
    have h2 : Tendsto (fun n => g n (σ ω)) atTop (𝓝[≥] (σ ω)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have h3 : Tendsto (fun n => min (Canadized.AV2.grid n ⌈σ ω * 2 ^ n⌉₊) t) atTop
            (𝓝 (min (σ ω) t)) :=
          (tendsto_nhds_of_tendsto_nhdsWithin h1).min tendsto_const_nhds
        rw [min_eq_left (hσt ω)] at h3
        exact h3
      · exact le_min (Canadized.AV2.grid_ceil_ge n (σ ω)) (hσt ω)
    exact (hXL.right_continuous ω (σ ω)).tendsto.comp h2
  let _ : MeasurableSpace Ω := 𝓕 t
  exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 hlim)

lemma finT_eq {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (ω : Ω) (r : ℝ≥0) (hr : τ ω = r) :
    finT τ ω = r := by
  unfold finT; rw [hr]; rfl

theorem smG {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (A : Set Ω)
    (hA : MeasurableSet[hτ.measurableSpace] A) (hAt : ∀ ω ∈ A, τ ω ≠ ⊤)
    (G : ℝ≥0 × ℝ → ℝ≥0∞) (hG : Measurable G)
    (φ : ℝ → (ℝ≥0 → ℝ) → ℝ≥0∞) (hφ : ∀ r, Measurable (φ r))
    (hJ : Measurable (fun p : ℝ × Ω => φ p.1 (postPath X (finT τ p.2) p.2)))
    (hJ' : Measurable (fun p : ℝ × Ω => φ p.1 (fun u => X u p.2))) :
    ∫⁻ ω in A, G (finT τ ω, X (finT τ ω) ω) *
        (∫⁻ r in Ioi (0 : ℝ), φ r (postPath X (finT τ ω) ω)) ∂P =
      (∫⁻ ω in A, G (finT τ ω, X (finT τ ω) ω) ∂P) *
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω', φ r (fun u => X u ω') ∂P := by
  have hXL := hX.isSNLevy
  set T := finT τ with hTdef
  have hT : Measurable T := measurable_finT 𝓕 τ hτ
  have hA' := (hτ.measurableSet A).mp hA
  have hAm : MeasurableSet A := (iSup_le fun t => 𝓕.le t) _ hA'.1
  have hXT : Measurable (fun ω => X (T ω) ω) :=
    Canadized.ETA.measurable_eval X hXL.measurable (fun ω t => hXL.right_continuous ω t) T hT
  set V : Ω → ℝ≥0∞ := fun ω => G (T ω, X (T ω) ω) with hVdef
  have hV : Measurable V := hG.comp (hT.prodMk hXT)
  have hAV : ∀ S : Set ℝ≥0∞, MeasurableSet S → ∀ t : ℝ≥0,
      MeasurableSet[𝓕 t] (A ∩ V ⁻¹' S ∩ {ω | T ω ≤ t}) := by
    intro S hS t
    have heq : A ∩ V ⁻¹' S ∩ {ω | T ω ≤ t} = (A ∩ {ω | τ ω ≤ t}) ∩
        {ω | G (Shared.stopAt t (τ ω), X (Shared.stopAt t (τ ω)) ω) ∈ S} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_setOf_eq]
      constructor
      · rintro ⟨⟨hA'', hS'⟩, hle⟩
        change G (T ω, X (T ω) ω) ∈ S at hS'
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hAt ω hA'')
        have hTr : T ω = r := finT_eq τ ω r hr.symm
        rw [hTr] at hle hS'
        have hst : Shared.stopAt t (τ ω) = r := by rw [← hr]; exact min_eq_right hle
        refine ⟨⟨hA'', ?_⟩, ?_⟩
        · rw [← hr]; exact WithTop.coe_le_coe.2 hle
        · rw [hst]; exact hS'
      · rintro ⟨⟨hA'', hle⟩, hS'⟩
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hAt ω hA'')
        have hTr : T ω = r := finT_eq τ ω r hr.symm
        have hrt : r ≤ t := by rw [← hr] at hle; exact WithTop.coe_le_coe.1 hle
        have hst : Shared.stopAt t (τ ω) = r := by rw [← hr]; exact min_eq_right hrt
        rw [hst] at hS'
        refine ⟨⟨hA'', ?_⟩, by rw [hTr]; exact hrt⟩
        show G (T ω, X (T ω) ω) ∈ S
        rw [hTr]; exact hS'
    rw [heq]
    exact (hA'.2 t).inter (hG.comp ((sm_measurable_stopAt 𝓕 τ hτ t).prodMk
      (measurable_X_stopAt 𝓕 P X hX τ hτ t)) hS)
  have hφr : ∀ ω, Measurable (fun r => φ r (postPath X (T ω) ω)) := fun ω =>
    hJ.comp (measurable_id.prodMk measurable_const)
  have hc : Measurable (fun r => ∫⁻ ω', φ r (fun u => X u ω') ∂P) := hJ'.lintegral_prod_right'
  calc ∫⁻ ω in A, V ω * (∫⁻ r in Ioi (0 : ℝ), φ r (postPath X (T ω) ω)) ∂P
      = ∫⁻ ω in A, (∫⁻ r in Ioi (0 : ℝ), V ω * φ r (postPath X (T ω) ω)) ∂P :=
        lintegral_congr fun ω => (lintegral_const_mul _ (hφr ω)).symm
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω in A, V ω * φ r (postPath X (T ω) ω) ∂P :=
        lintegral_lintegral_swap ((hV.comp measurable_fst).mul
          (hJ.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω in A, ∫⁻ ω', V ω * φ r (fun u => X u ω') ∂P ∂P := by
        refine lintegral_congr fun r => ?_
        exact sm_freeze 𝓕 P X hX T hT hAm hV hAV
          (F := fun z : ℝ≥0∞ × (ℝ≥0 → ℝ) => z.1 * φ r z.2)
          (measurable_fst.mul ((hφ r).comp measurable_snd))
    _ = ∫⁻ r in Ioi (0 : ℝ), (∫⁻ ω in A, V ω ∂P) * (∫⁻ ω', φ r (fun u => X u ω') ∂P) := by
        refine lintegral_congr fun r => ?_
        rw [← lintegral_mul_const _ hV]
        refine lintegral_congr fun ω => ?_
        exact lintegral_const_mul _ (hJ'.comp (measurable_const.prodMk measurable_id))
    _ = _ := lintegral_const_mul _ hc

lemma measurable_expq (q : ℝ) :
    Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(q * t)))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)

lemma nuq_prod_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (k : ℝ × Ω → ℝ≥0∞) (hk : Measurable k) :
    ∫⁻ p, k p ∂((nuq q).prod P) =
      ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * t))) * k (t, ω)) ∂P := by
  rw [lintegral_prod_symm _ hk.aemeasurable]
  refine lintegral_congr fun ω => ?_
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_expq q)
    (show Measurable (fun t => k (t, ω)) from hk.comp (measurable_id.prodMk measurable_const))

lemma measurable_infQ_gen {β : Type*} [MeasurableSpace β] (Z : ℝ≥0 → β → ℝ)
    (hZm : ∀ t, Measurable (Z t)) (hrc : ∀ b t, ContinuousWithinAt (fun t => Z t b) (Ici t) t)
    (S : β → ℝ≥0) (hS : Measurable S) : Measurable (fun b => infQ (fun u => Z u b) (S b)) :=
  Measurable.iInf fun r =>
    Canadized.ETA.measurable_eval Z hZm hrc (fun b => min (S b) ((r : ℝ).toNNReal))
      (hS.min measurable_const)

lemma measurable_Xp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) : Measurable (fun p : ℝ × Ω => X (Real.toNNReal p.1) p.2) :=
  (measurable_joint_of_rc X hX.measurable (fun ω t => hX.right_continuous ω t)).comp
    (measurable_real_toNNReal.prodMap measurable_id)

lemma sInf_eq_infQ (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t) (s : ℝ≥0)
    (hb : BddBelow (f '' Icc 0 s)) : sInf (f '' Icc 0 s) = infQ f s := by
  apply le_antisymm
  · exact le_ciInf fun r => csInf_le hb ⟨_, ⟨zero_le, min_le_left _ _⟩, rfl⟩
  · exact le_csInf ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact infQ_le f hrc s hb hu)

lemma Icc_zero_eq (t : ℝ≥0) : Icc (0 : ℝ≥0) t = Iic t := by ext u; simp

noncomputable def phiH (q y : ℝ) (h : ℝ → ℝ≥0∞) (r : ℝ) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(q * r))) *
    (if 0 < y + infQ f (Real.toNNReal r) then h (y + f (Real.toNNReal r)) else 0)

lemma measurable_phiH (q y : ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) (r : ℝ) :
    Measurable (phiH q y h r) := by
  unfold phiH
  exact measurable_const.mul (Measurable.ite
    (measurableSet_lt measurable_const (measurable_const.add (measurable_infQ _)))
    (hh.comp (measurable_const.add (measurable_pi_apply _))) measurable_const)

theorem Lk_eq {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) (y : ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), phiH q y h r (fun u => X u ω)) ∂P =
      ∫⁻ p, (if -Ynr X p < y then ∫⁻ s, h (y + s + Ynr X p) ∂(expLaw (kap P X q)) else 0)
        ∂((nuq q).prod P) := by
  have hXL := hX.isSNLevy
  have := nuq_finite hq
  have hYm := measurable_Ynr hXL
  set k : ℝ × Ω → ℝ≥0∞ := fun p =>
    if -Ynr X p < y then h (y + X (Real.toNNReal p.1) p.2) else 0 with hkdef
  have hkm : Measurable k := Measurable.ite (measurableSet_lt hYm.neg measurable_const)
    (hh.comp (measurable_const.add (measurable_Xp hXL))) measurable_const
  set k' : ℝ × Ω → ℝ≥0∞ := fun p =>
    if 0 < y + infQ (fun u => X u p.2) (Real.toNNReal p.1) then
      h (y + X (Real.toNNReal p.1) p.2) else 0 with hk'def
  have hk'm : Measurable k' := Measurable.ite
    (measurableSet_lt measurable_const (measurable_const.add (measurable_infQ_gen
      (fun u (p : ℝ × Ω) => X u p.2) (fun t => (hXL.measurable t).comp measurable_snd)
      (fun p t => hXL.right_continuous p.2 t) _ (measurable_real_toNNReal.comp measurable_fst))))
    (hh.comp (measurable_const.add (measurable_Xp hXL))) measurable_const
  have hA : ∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), phiH q y h r (fun u => X u ω)) ∂P =
      ∫⁻ p, k' p ∂((nuq q).prod P) := by
    rw [nuq_prod_eq P q k' hk'm]; rfl
  have hB : ∀ t : ℝ, ∫⁻ ω, k' (t, ω) ∂P = ∫⁻ ω, k (t, ω) ∂P := by
    intro t
    set t' := Real.toNNReal t with ht'
    have hg : Measurable (fun z : ℝ × ℝ => if z.2 < y then h (y + z.1 - z.2) else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_const)
        (hh.comp ((measurable_const.add measurable_fst).sub measurable_snd)) measurable_const
    have hS : Measurable (fun ω => sSup ((fun u => X u ω) '' Icc 0 t')) := by
      have := (Avram2004.Canadized.AV1.measurable_sup 𝓕 P X hX 0 t').mono (𝓕.le t') le_rfl
      simpa only [zero_add] using this
    have hI : Measurable (fun ω => sInf ((fun u => X u ω) '' Icc 0 t')) := by
      have : (fun ω => sInf ((fun u => X u ω) '' Icc 0 t')) =
          fun ω => infQ (fun u => X u ω) t' :=
        funext fun ω => sInf_eq_infQ _ (hXL.right_continuous ω) t' (X_bdd hXL ω t')
      rw [this]
      exact (measurable_infQ t').comp (measurable_pi_lambda _ fun u => hXL.measurable u)
    have hF1 : Measurable (fun ω => (sSup ((fun u => X u ω) '' Icc 0 t'),
        sSup ((fun u => X u ω) '' Icc 0 t') - X t' ω)) := hS.prodMk (hS.sub (hXL.measurable t'))
    have hF2 : Measurable (fun ω => (X t' ω - sInf ((fun u => X u ω) '' Icc 0 t'),
        -sInf ((fun u => X u ω) '' Icc 0 t'))) := ((hXL.measurable t').sub hI).prodMk hI.neg
    have e1 := lintegral_map (μ := P) hg hF1
    have e2 := lintegral_map (μ := P) hg hF2
    rw [S_duality P X hXL t'] at e1
    rw [e1] at e2
    have h1 : ∫⁻ ω, k' (t, ω) ∂P = ∫⁻ ω, (if -sInf ((fun u => X u ω) '' Icc 0 t') < y then
        h (y + (X t' ω - sInf ((fun u => X u ω) '' Icc 0 t')) -
          -sInf ((fun u => X u ω) '' Icc 0 t')) else 0) ∂P := by
      refine lintegral_congr fun ω => ?_
      have hiff : 0 < y + infQ (fun u => X u ω) t' ↔
          -sInf ((fun u => X u ω) '' Icc 0 t') < y := by
        rw [← infQ_pos_iff _ (hXL.right_continuous ω) (X_ls hXL ω) y t' (X_bdd hXL ω t'),
          sInf_pos_iff _ (hXL.right_continuous ω) (X_ls hXL ω) y t' (X_bdd hXL ω t')]
        constructor <;> intro <;> linarith
      simp only [hk'def]
      by_cases hc : 0 < y + infQ (fun u => X u ω) t'
      · rw [if_pos hc, if_pos (hiff.1 hc)]; congr 1; ring
      · rw [if_neg hc, if_neg (fun h' => hc (hiff.2 h'))]
    have h2 : ∫⁻ ω, k (t, ω) ∂P = ∫⁻ ω, (if sSup ((fun u => X u ω) '' Icc 0 t') - X t' ω < y then
        h (y + sSup ((fun u => X u ω) '' Icc 0 t') -
          (sSup ((fun u => X u ω) '' Icc 0 t') - X t' ω)) else 0) ∂P := by
      refine lintegral_congr fun ω => ?_
      have hY : -Ynr X (t, ω) = sSup ((fun u => X u ω) '' Icc 0 t') - X t' ω := by
        unfold Ynr; rw [Icc_zero_eq]; ring
      simp only [hkdef, hY]
      by_cases hc : sSup ((fun u => X u ω) '' Icc 0 t') - X t' ω < y
      · rw [if_pos hc, if_pos hc]; congr 1; ring
      · rw [if_neg hc, if_neg hc]
    rw [h1, h2]
    exact e2.symm
  have hC : ∫⁻ p, k' p ∂((nuq q).prod P) = ∫⁻ p, k p ∂((nuq q).prod P) := by
    rw [lintegral_prod _ hk'm.aemeasurable, lintegral_prod _ hkm.aemeasurable]
    exact lintegral_congr fun t => hB t
  set F : ℝ × ℝ → ℝ≥0∞ := fun z => if -z.2 < y then h (y + z.1 + z.2) else 0 with hFdef
  have hFm : Measurable F := Measurable.ite (measurableSet_lt measurable_snd.neg measurable_const)
    (hh.comp ((measurable_const.add measurable_fst).add measurable_snd)) measurable_const
  have hpair : Measurable (fun p : ℝ × Ω => (supP X p, Ynr X p)) :=
    (measurable_supP hXL).prodMk hYm
  have hD : ∫⁻ p, k p ∂((nuq q).prod P) = ∫⁻ p, F (supP X p, Ynr X p) ∂((nuq q).prod P) := by
    refine lintegral_congr fun p => ?_
    have : X (Real.toNNReal p.1) p.2 = supP X p + Ynr X p := by unfold supP; ring
    simp only [hkdef, hFdef, this, add_assoc]
  rw [hA, hC, hD, ← lintegral_map hFm hpair, ← joint_law 𝓕 P X hX hq,
    lintegral_prod_symm _ hFm.aemeasurable, lintegral_map hFm.lintegral_prod_left' hYm]
  refine lintegral_congr fun p => ?_
  simp only [hFdef]
  by_cases hc : -Ynr X p < y
  · simp only [if_pos hc]
  · simp only [if_neg hc, lintegral_zero]

lemma expLaw_exp {κ v : ℝ} (hκ : 0 < κ) (hv : v < κ) (y z : ℝ) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (v * (y + s + z))) ∂(expLaw κ) =
      ENNReal.ofReal (κ * Real.exp (v * (y + z)) * (κ - v)⁻¹) := by
  have hd : Measurable (fun a : ℝ => ENNReal.ofReal (κ * Real.exp (-(κ * a)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg))
  show ∫⁻ s, _ ∂((volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun a => ENNReal.ofReal (κ * Real.exp (-(κ * a))))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd
    (show Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (v * (y + s + z)))) by fun_prop)]
  have hpt : ∀ s : ℝ, ((fun a : ℝ => ENNReal.ofReal (κ * Real.exp (-(κ * a)))) *
      fun s => ENNReal.ofReal (Real.exp (v * (y + s + z)))) s =
      ENNReal.ofReal (κ * Real.exp (v * (y + z))) * ENNReal.ofReal (Real.exp ((v - κ) * s)) := by
    intro s
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : Real.exp (-(κ * s)) * Real.exp (v * (y + s + z)) =
        Real.exp (v * (y + z)) * Real.exp ((v - κ) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc κ * Real.exp (-(κ * s)) * Real.exp (v * (y + s + z))
        = κ * (Real.exp (-(κ * s)) * Real.exp (v * (y + s + z))) := by ring
      _ = _ := by rw [this]; ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_Ioi (by linarith),
    ← ENNReal.ofReal_mul (by positivity), neg_sub]

lemma expLaw_ind {κ : ℝ} (hκ : 0 < κ) (b y z : ℝ) (hc : y + z ≤ b) :
    ∫⁻ s, (if b < y + s + z then (1 : ℝ≥0∞) else 0) ∂(expLaw κ) =
      ENNReal.ofReal (Real.exp (-(κ * (b - y - z)))) := by
  have : (fun s => if b < y + s + z then (1 : ℝ≥0∞) else 0) = (Ioi (b - y - z)).indicator 1 := by
    funext s
    by_cases hs : b < y + s + z
    · rw [if_pos hs, indicator_of_mem (show s ∈ Ioi (b - y - z) by simp only [mem_Ioi]; linarith)]
      rfl
    · rw [if_neg hs, indicator_of_notMem (show s ∉ Ioi (b - y - z) by
        simp only [mem_Ioi]; linarith)]
  rw [this, lintegral_indicator_one measurableSet_Ioi, expLaw_Ioi hκ, max_eq_left (by linarith)]

lemma hat_swap {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {y : ℝ} (hy : 0 < y) (g : ℝ × Ω → ℝ≥0∞) :
    ∫⁻ p, (if -Ynr X p < y then g p else 0) ∂((nuq q).prod P) =
      ∫⁻ p, (if -Ynr X p ≤ y then g p else 0) ∂((nuq q).prod P) := by
  have h0 := hat 𝓕 P X hX hq y hy
  have hae : ∀ᵐ p ∂((nuq q).prod P), p ∉ {p | -Ynr X p = y} :=
    measure_eq_zero_iff_ae_notMem.1 h0
  refine lintegral_congr_ae (hae.mono fun p hp => ?_)
  dsimp only
  by_cases h1 : -Ynr X p < y
  · rw [if_pos h1, if_pos h1.le]
  · rw [if_neg h1, if_neg (fun h2 => hp (le_antisymm h2 (not_lt.1 h1)))]

noncomputable def Hv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (q v y : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, (if -Ynr X p ≤ y then ENNReal.ofReal (Real.exp (v * Ynr X p)) else 0) ∂((nuq q).prod P)

noncomputable def Lkw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (q y : ℝ) (h : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), phiH q y h r (fun u => X u ω)) ∂P

noncomputable def expv (v : ℝ) : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (v * z))

lemma measurable_expv (v : ℝ) : Measurable (expv v) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))

noncomputable def indb (b : ℝ) : ℝ → ℝ≥0∞ := fun z => if b < z then 1 else 0

lemma measurable_indb (b : ℝ) : Measurable (indb b) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem Lk_exp {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v y : ℝ} (hq : 0 < q) (hv : v < kap P X q) (hy : 0 < y) :
    Lkw P X q y (expv v) =
      ENNReal.ofReal (kap P X q * Real.exp (v * y) * (kap P X q - v)⁻¹) * Hv P X q v y := by
  have hκ := kap_pos 𝓕 P X hX hq
  have hYm := measurable_Ynr hX.isSNLevy
  have hm : Measurable (fun p : ℝ × Ω =>
      if -Ynr X p < y then ENNReal.ofReal (Real.exp (v * Ynr X p)) else 0) :=
    Measurable.ite (measurableSet_lt hYm.neg measurable_const)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hYm)))
      measurable_const
  have hc : 0 ≤ kap P X q * Real.exp (v * y) * (kap P X q - v)⁻¹ :=
    mul_nonneg (mul_nonneg hκ.le (Real.exp_pos _).le) (inv_nonneg.2 (by linarith))
  unfold Lkw
  rw [Lk_eq 𝓕 P X hX hq y (measurable_expv v)]
  calc _ = ∫⁻ p, ENNReal.ofReal (kap P X q * Real.exp (v * y) * (kap P X q - v)⁻¹) *
        (if -Ynr X p < y then ENNReal.ofReal (Real.exp (v * Ynr X p)) else 0)
        ∂((nuq q).prod P) := by
        refine lintegral_congr fun p => ?_
        by_cases hcp : -Ynr X p < y
        · rw [if_pos hcp, if_pos hcp]
          simp only [expv]
          rw [expLaw_exp hκ hv, ← ENNReal.ofReal_mul hc]
          congr 1; rw [mul_add, Real.exp_add]; ring
        · rw [if_neg hcp, if_neg hcp, mul_zero]
    _ = _ := by
        rw [lintegral_const_mul _ hm]
        congr 1
        exact hat_swap 𝓕 P X hX hq hy _

theorem Lk_ind {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q y b : ℝ} (hq : 0 < q) (hy : 0 < y) (hyb : y ≤ b) :
    Lkw P X q y (indb b) =
      ENNReal.ofReal (Real.exp (-(kap P X q * b)) * Real.exp (kap P X q * y)) * Gq P X q y := by
  have hκ := kap_pos 𝓕 P X hX hq
  have hYm := measurable_Ynr hX.isSNLevy
  have hm : Measurable (fun p : ℝ × Ω =>
      if -Ynr X p < y then ENNReal.ofReal (Real.exp (kap P X q * Ynr X p)) else 0) :=
    Measurable.ite (measurableSet_lt hYm.neg measurable_const)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hYm)))
      measurable_const
  unfold Lkw
  rw [Lk_eq 𝓕 P X hX hq y (measurable_indb b)]
  calc _ = ∫⁻ p, ENNReal.ofReal (Real.exp (-(kap P X q * b)) * Real.exp (kap P X q * y)) *
        (if -Ynr X p < y then ENNReal.ofReal (Real.exp (kap P X q * Ynr X p)) else 0)
        ∂((nuq q).prod P) := by
        refine lintegral_congr fun p => ?_
        by_cases hcp : -Ynr X p < y
        · rw [if_pos hcp, if_pos hcp]
          simp only [indb]
          rw [expLaw_ind hκ b y (Ynr X p) (by linarith [Ynr_nonpos hX.isSNLevy p]),
            ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
        · rw [if_neg hcp, if_neg hcp, mul_zero]
    _ = _ := by
        rw [lintegral_const_mul _ hm]
        congr 1
        exact hat_swap 𝓕 P X hX hq hy _

lemma inner_ibp {α x z : ℝ} (hα : 0 < α) (hz : 0 ≤ z) :
    ∫⁻ u in Ioc 0 x, (if z ≤ u then ENNReal.ofReal (α * Real.exp (α * u)) else 0) =
      if z ≤ x then ENNReal.ofReal (Real.exp (α * x) - Real.exp (α * z)) else 0 := by
  have hind : (fun u => if z ≤ u then ENNReal.ofReal (α * Real.exp (α * u)) else 0) =
      (Ici z).indicator (fun u => ENNReal.ofReal (α * Real.exp (α * u))) := by
    funext u; simp only [indicator_apply, mem_Ici]
  rw [hind, setLIntegral_indicator measurableSet_Ici]
  by_cases hzx : z ≤ x
  · rw [if_pos hzx]
    have hIoc : ∫⁻ u in Ioc z x, ENNReal.ofReal (α * Real.exp (α * u)) =
        ENNReal.ofReal (Real.exp (α * x) - Real.exp (α * z)) := by
      have hcont : Continuous (fun u => α * Real.exp (α * u)) := by fun_prop
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun u => by positivity), ← intervalIntegral.integral_of_le hzx]
      congr 1
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => Real.exp (α * u))
        (fun u _ => ?_) (hcont.intervalIntegrable _ _)
      exact ((hasDerivAt_id' u).const_mul α).exp.congr_deriv (by ring)
    apply le_antisymm
    · calc ∫⁻ u in Ici z ∩ Ioc 0 x, ENNReal.ofReal (α * Real.exp (α * u))
          ≤ ∫⁻ u in Icc z x, ENNReal.ofReal (α * Real.exp (α * u)) :=
            lintegral_mono_set fun u hu => ⟨hu.1, hu.2.2⟩
        _ = ∫⁻ u in Ioc z x, ENNReal.ofReal (α * Real.exp (α * u)) :=
            setLIntegral_congr Ioc_ae_eq_Icc.symm
        _ = _ := hIoc
    · rw [← hIoc]
      exact lintegral_mono_set fun u hu => ⟨le_of_lt hu.1, lt_of_le_of_lt hz hu.1, hu.2⟩
  · rw [if_neg hzx]
    have : Ici z ∩ Ioc 0 x = ∅ := by
      ext u; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, -, h2⟩; exact hzx (h1.trans h2)
    rw [this, Measure.restrict_empty, lintegral_zero_measure]

lemma ofReal_exp_mul (a b : ℝ) :
    ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) = ENNReal.ofReal (Real.exp (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

theorem ibp {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v x : ℝ} (hq : 0 < q) (hv : v < kap P X q) :
    ENNReal.ofReal (Real.exp ((kap P X q - v) * x)) * Gq P X q x =
      (∫⁻ u in Ioc 0 x, ENNReal.ofReal ((kap P X q - v) * Real.exp ((kap P X q - v) * u)) *
        Gq P X q u) + Hv P X q v x := by
  have hXL := hX.isSNLevy
  have := nuq_finite hq
  set κ := kap P X q with hκdef
  set α := κ - v with hαdef
  have hα : 0 < α := by rw [hαdef]; linarith
  have hYm := measurable_Ynr hXL
  set μ := (nuq q).prod P
  have hgm : Measurable (fun z : ℝ × (ℝ × Ω) =>
      if -Ynr X z.2 ≤ z.1 then ENNReal.ofReal (Real.exp (κ * Ynr X z.2)) else 0) :=
    Measurable.ite (measurableSet_le (hYm.comp measurable_snd).neg measurable_fst)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hYm.comp measurable_snd)))) measurable_const
  have hdens : Measurable (fun u : ℝ => ENNReal.ofReal (α * Real.exp (α * u))) := by fun_prop
  have step1 : ∫⁻ u in Ioc 0 x, ENNReal.ofReal (α * Real.exp (α * u)) * Gq P X q u =
      ∫⁻ p, ENNReal.ofReal (Real.exp (κ * Ynr X p)) *
        (if -Ynr X p ≤ x then ENNReal.ofReal (Real.exp (α * x) - Real.exp (α * -Ynr X p)) else 0)
        ∂μ := by
    unfold Gq
    calc ∫⁻ u in Ioc 0 x, ENNReal.ofReal (α * Real.exp (α * u)) *
          (∫⁻ p, (if -Ynr X p ≤ u then ENNReal.ofReal (Real.exp (κ * Ynr X p)) else 0) ∂μ)
        = ∫⁻ u in Ioc 0 x, (∫⁻ p, ENNReal.ofReal (α * Real.exp (α * u)) *
            (if -Ynr X p ≤ u then ENNReal.ofReal (Real.exp (κ * Ynr X p)) else 0) ∂μ) := by
          refine lintegral_congr fun u => ?_
          exact (lintegral_const_mul _ (hgm.comp (measurable_const.prodMk measurable_id))).symm
      _ = ∫⁻ p, (∫⁻ u in Ioc 0 x, ENNReal.ofReal (α * Real.exp (α * u)) *
            (if -Ynr X p ≤ u then ENNReal.ofReal (Real.exp (κ * Ynr X p)) else 0)) ∂μ :=
          lintegral_lintegral_swap ((hdens.comp measurable_fst).mul hgm).aemeasurable
      _ = ∫⁻ p, ENNReal.ofReal (Real.exp (κ * Ynr X p)) *
            (∫⁻ u in Ioc 0 x, (if -Ynr X p ≤ u then ENNReal.ofReal (α * Real.exp (α * u)) else 0))
            ∂μ := by
          refine lintegral_congr fun p => ?_
          rw [← lintegral_const_mul _ (Measurable.ite measurableSet_Ici hdens measurable_const)]
          refine lintegral_congr fun u => ?_
          by_cases hc : -Ynr X p ≤ u
          · rw [if_pos hc, if_pos hc, mul_comm]
          · rw [if_neg hc, if_neg hc, mul_zero, mul_zero]
      _ = _ := by
          refine lintegral_congr fun p => ?_
          rw [inner_ibp hα (by linarith [Ynr_nonpos hXL p])]
  have hm1 : Measurable (fun p : ℝ × Ω => ENNReal.ofReal (Real.exp (κ * Ynr X p)) *
      (if -Ynr X p ≤ x then ENNReal.ofReal (Real.exp (α * x) - Real.exp (α * -Ynr X p)) else 0)) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hYm))).mul
      (Measurable.ite (measurableSet_le hYm.neg measurable_const)
        (ENNReal.measurable_ofReal.comp (measurable_const.sub
          (Real.measurable_exp.comp (measurable_const.mul hYm.neg)))) measurable_const)
  have hB : Measurable (fun p : ℝ × Ω =>
      if -Ynr X p ≤ x then ENNReal.ofReal (Real.exp (v * Ynr X p)) else 0) :=
    Measurable.ite (measurableSet_le hYm.neg measurable_const)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hYm)))
      measurable_const
  have hL : ENNReal.ofReal (Real.exp (α * x)) * Gq P X q x =
      ∫⁻ p, (ENNReal.ofReal (Real.exp (κ * Ynr X p)) *
        (if -Ynr X p ≤ x then ENNReal.ofReal (Real.exp (α * x) - Real.exp (α * -Ynr X p)) else 0)
        + (if -Ynr X p ≤ x then ENNReal.ofReal (Real.exp (v * Ynr X p)) else 0)) ∂μ := by
    unfold Gq
    rw [← hκdef]
    have hgx : Measurable (fun p : ℝ × Ω =>
        if -Ynr X p ≤ x then ENNReal.ofReal (Real.exp (κ * Ynr X p)) else 0) :=
      Measurable.ite (measurableSet_le hYm.neg measurable_const)
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hYm)))
        measurable_const
    rw [← lintegral_const_mul _ hgx]
    refine lintegral_congr fun p => ?_
    by_cases hc : -Ynr X p ≤ x
    · simp only [if_pos hc]
      have hle : Real.exp (α * -Ynr X p) ≤ Real.exp (α * x) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hc hα.le)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (by linarith)) (Real.exp_pos _).le]
      congr 1
      have e1 : Real.exp (κ * Ynr X p) * Real.exp (α * -Ynr X p) = Real.exp (v * Ynr X p) := by
        rw [← Real.exp_add]; congr 1; rw [hαdef]; ring
      have e2 : Real.exp (α * x) * Real.exp (κ * Ynr X p) =
          Real.exp (κ * Ynr X p) * Real.exp (α * x) := mul_comm _ _
      rw [e2, mul_sub, e1]; ring
    · simp only [if_neg hc, mul_zero, add_zero]
  rw [hL, lintegral_add_left hm1, ← step1]
  rfl

theorem ZZ_int {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v x : ℝ} (hq : 0 < q) (hv : v < kap P X q) (hx : 0 < x) :
    ∫ y in (0 : ℝ)..x, Real.exp (-(v * y)) * WW P X q y =
      kap P X q / (kap P X q - v) *
        (∫⁻ u in Ioc 0 x, ENNReal.ofReal ((kap P X q - v) * Real.exp ((kap P X q - v) * u)) *
          Gq P X q u).toReal := by
  have hXL := hX.isSNLevy
  set κ := kap P X q with hκdef
  set α := κ - v with hαdef
  have hα : 0 < α := by rw [hαdef]; linarith
  have hW : WW P X q = Wq P X q := W_eq_Wq 𝓕 P X hX hq
  rw [intervalIntegral.integral_of_le hx.le]
  calc ∫ y in Ioc 0 x, Real.exp (-(v * y)) * WW P X q y
      = ∫ y in Ioc 0 x, κ / α * (α * Real.exp (α * y) * (Gq P X q y).toReal) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
        rw [hW]
        unfold Wq
        rw [← hκdef, if_neg (not_le.2 hy.1)]
        have : Real.exp (α * y) = Real.exp (-(v * y)) * Real.exp (κ * y) := by
          rw [← Real.exp_add]; congr 1; rw [hαdef]; ring
        rw [this]
        field_simp
    _ = κ / α * ∫ y in Ioc 0 x, α * Real.exp (α * y) * (Gq P X q y).toReal :=
        integral_const_mul _ _
    _ = _ := by
        congr 1
        rw [integral_eq_lintegral_of_nonneg_ae
          (f := fun y => α * Real.exp (α * y) * (Gq P X q y).toReal) (ae_of_all _ fun y => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
          (((measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
            (ENNReal.measurable_toReal.comp (measurable_Gq P hXL q))).aestronglyMeasurable)]
        congr 1
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (Gq_ne_top 𝓕 P X hX hq y)]

noncomputable def phi0 (q v r : ℝ) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(q * r))) * ENNReal.ofReal (Real.exp (v * f (Real.toNNReal r)))

noncomputable def Kc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (q v : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω, phi0 q v r (fun u => X u ω) ∂P

lemma measurable_phi0 (q v r : ℝ) : Measurable (phi0 q v r) := by
  unfold phi0
  exact measurable_const.mul (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply _))))

lemma e3 (a b c : ℝ) : ENNReal.ofReal (Real.exp a) *
    (ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (Real.exp c)) =
      ENNReal.ofReal (Real.exp (a + b + c)) := by
  rw [ofReal_exp_mul, ofReal_exp_mul, add_assoc]

theorem Kc_eq {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v : ℝ} (hq : 0 < q) (hv0 : 0 ≤ v) (hv : v < kap P X q) :
    Kc P X q v = ENNReal.ofReal ((q - Shared.psi P X v)⁻¹) := by
  have hψ : Shared.psi P X v < q := (psi_lt_iff 𝓕 P X hX hq hv0).2 hv
  unfold Kc phi0
  have h1 : ∀ r : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(q * r))) *
      ENNReal.ofReal (Real.exp (v * X (Real.toNNReal r) ω)) ∂P =
      ENNReal.ofReal (Real.exp (-(q * r))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (v * X (Real.toNNReal r) ω)) ∂P := fun r =>
    lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (hX.isSNLevy.measurable _))))
  rw [lintegral_congr fun r => h1 r, time_mgf 𝓕 P X hX hv0 q]
  have h2 : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-(q * t))) *
      ENNReal.ofReal (Real.exp (t * Shared.psi P X v)) =
      ENNReal.ofReal (Real.exp ((Shared.psi P X v - q) * t)) := by
    intro t; rw [ofReal_exp_mul]; congr 2; ring
  rw [lintegral_congr fun t => h2 t, lintegral_exp_Ioi (by linarith)]
  congr 1; rw [neg_sub]

lemma lint_split (τ : ℝ≥0) (H : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), H r =
      (∫⁻ r in Ioi (0 : ℝ), (if r < (τ : ℝ) then H r else 0)) +
        ∫⁻ s in Ioi (0 : ℝ), H (s + τ) := by
  rw [← setLIntegral_Ioi_shift H (τ : ℝ)]
  have hind : (fun r => if r < (τ : ℝ) then H r else 0) = (Iio (τ : ℝ)).indicator H := by
    funext r; simp only [indicator_apply, mem_Iio]
  rw [hind, setLIntegral_indicator measurableSet_Iio]
  rcases eq_or_lt_of_le τ.coe_nonneg with h0 | hpos
  · rw [← h0, Iio_inter_Ioi, Ioo_self, Measure.restrict_empty, lintegral_zero_measure, zero_add]
  · have hU : Ioi (0 : ℝ) = (Iio (τ : ℝ) ∩ Ioi 0) ∪ Ici (τ : ℝ) := by
      ext r
      simp only [mem_Ioi, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
      constructor
      · intro h
        by_cases hr : r < τ
        · exact Or.inl ⟨hr, h⟩
        · exact Or.inr (not_lt.1 hr)
      · rintro (⟨-, h⟩ | h)
        · exact h
        · linarith
    rw [show ∫⁻ r in Ioi (0 : ℝ), H r = ∫⁻ r in (Iio (τ : ℝ) ∩ Ioi 0) ∪ Ici (τ : ℝ), H r by
      rw [← hU]]
    rw [lintegral_union measurableSet_Ici]
    · congr 1
      exact setLIntegral_congr Ioi_ae_eq_Ici.symm
    · rw [Set.disjoint_left]
      rintro r ⟨h1, -⟩ h2
      exact absurd (show r < τ from h1) (not_lt.2 (show (τ : ℝ) ≤ r from h2))

lemma toNNReal_add_coe {s : ℝ} (hs : 0 < s) (τ : ℝ≥0) :
    Real.toNNReal (s + τ) = τ + Real.toNNReal s := by
  rw [Real.toNNReal_add hs.le τ.coe_nonneg, Real.toNNReal_coe, add_comm]

lemma lt_Tminus_iff' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {x : ℝ} (hx : 0 < x) (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < Exit.Tminus x X 0 ω ↔ 0 < x + infQ (fun u => X u ω) t := by
  rw [lt_Tminus_iff ω (hX.right_continuous ω) (hX.start_zero ω) hx t]
  exact infQ_pos_iff _ (hX.right_continuous ω) (X_ls hX ω) x t (X_bdd hX ω t)

noncomputable def Gx (q v x : ℝ) : ℝ≥0 × ℝ → ℝ≥0∞ :=
  fun z => ENNReal.ofReal (Real.exp (-q * (z.1 : ℝ) + v * (x + z.2)))

lemma measurable_Gx (q v x : ℝ) : Measurable (Gx q v x) := by
  unfold Gx; fun_prop

lemma omega_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {q v x : ℝ} (hx : 0 < x) (ω : Ω) :
    ENNReal.ofReal (Real.exp (v * x)) * (∫⁻ r in Ioi (0 : ℝ), phi0 q v r (fun u => X u ω)) =
      (∫⁻ r in Ioi (0 : ℝ), phiH q x (expv v) r (fun u => X u ω)) +
      (if Exit.Tminus x X 0 ω ≠ ⊤ then
        Gx q v x (finT (Exit.Tminus x X 0) ω, X (finT (Exit.Tminus x X 0) ω) ω) *
          (∫⁻ s in Ioi (0 : ℝ), phi0 q v s (postPath X (finT (Exit.Tminus x X 0) ω) ω))
        else 0) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hpt : ∀ r : ℝ, 0 < x + infQ (fun u => X u ω) (Real.toNNReal r) →
      ENNReal.ofReal (Real.exp (v * x)) * phi0 q v r (fun u => X u ω) =
        phiH q x (expv v) r (fun u => X u ω) := by
    intro r hr
    simp only [phi0, phiH, expv, if_pos hr]
    rw [e3, ofReal_exp_mul]; congr 2; ring
  by_cases hT : Exit.Tminus x X 0 ω = ⊤
  · rw [if_neg (not_not.2 hT), add_zero]
    refine lintegral_congr fun r => hpt r ?_
    rw [← lt_Tminus_iff' hX hx ω, hT]; exact WithTop.coe_lt_top _
  · rw [if_pos hT]
    obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.1 hT
    rw [finT_eq _ ω τ hτ.symm, lint_split τ]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hiff : r < (τ : ℝ) ↔ 0 < x + infQ (fun u => X u ω) (Real.toNNReal r) := by
        rw [← lt_Tminus_iff' hX hx ω, ← hτ, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe,
          Real.coe_toNNReal _ (le_of_lt hr)]
      by_cases hc : r < (τ : ℝ)
      · rw [if_pos hc]; exact hpt r (hiff.1 hc)
      · rw [if_neg hc]
        simp only [phiH, if_neg (fun h => hc (hiff.2 h)), mul_zero]
    · rw [← lintegral_const_mul' _ _ (by unfold Gx; exact ENNReal.ofReal_ne_top)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      simp only [phi0, Gx, postPath, toNNReal_add_coe hs τ]
      rw [e3, e3]; congr 2; ring

lemma mset_ne_top {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} := by
  have : {ω | τ ω ≠ ⊤} = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ⟨n, by rw [← ht]; exact WithTop.coe_le_coe.2 hn⟩
    · rintro ⟨n, hn⟩ h
      rw [h] at hn
      exact absurd hn (by simp)
  rw [this]
  exact MeasurableSet.iUnion fun n => hτ.measurableSet_le' _

lemma mset_of_tau {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) : MeasurableSet A :=
  (iSup_le fun t => 𝓕.le t) _ ((hτ.measurableSet A).mp hA).1

section meas
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

lemma measurable_phi0_path (hX : Shared.IsSNLevy P X) (q v : ℝ) :
    Measurable (fun p : ℝ × Ω => phi0 q v p.1 (fun u => X u p.2)) := by
  unfold phi0
  exact ((measurable_expq q).comp measurable_fst).mul (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (measurable_Xp hX))))

lemma measurable_post_eval (hX : Shared.IsSNLevy P X) (D : Ω → ℝ≥0) (hD : Measurable D)
    (U : ℝ × Ω → ℝ≥0) (hU : Measurable U) :
    Measurable (fun p : ℝ × Ω => postPath X (D p.2) p.2 (U p)) := by
  unfold postPath
  have hZ : ∀ t, Measurable (fun p : ℝ × Ω => X t p.2) := fun t =>
    (hX.measurable t).comp measurable_snd
  have hrc : ∀ (b : ℝ × Ω) t, ContinuousWithinAt (fun t => X t b.2) (Ici t) t :=
    fun b t => hX.right_continuous b.2 t
  exact (Canadized.ETA.measurable_eval (fun t (p : ℝ × Ω) => X t p.2) hZ hrc _
    ((hD.comp measurable_snd).add hU)).sub
    (Canadized.ETA.measurable_eval (fun t (p : ℝ × Ω) => X t p.2) hZ hrc _ (hD.comp measurable_snd))

lemma measurable_phi0_post (hX : Shared.IsSNLevy P X) (q v : ℝ) (D : Ω → ℝ≥0)
    (hD : Measurable D) :
    Measurable (fun p : ℝ × Ω => phi0 q v p.1 (postPath X (D p.2) p.2)) := by
  unfold phi0
  exact ((measurable_expq q).comp measurable_fst).mul (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (measurable_post_eval hX D hD _
      (measurable_real_toNNReal.comp measurable_fst)))))

lemma measurable_phiH_path (hX : Shared.IsSNLevy P X) (q y : ℝ) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    Measurable (fun p : ℝ × Ω => phiH q y h p.1 (fun u => X u p.2)) := by
  unfold phiH
  exact ((measurable_expq q).comp measurable_fst).mul (Measurable.ite
    (measurableSet_lt measurable_const (measurable_const.add (measurable_infQ_gen
      (fun u (p : ℝ × Ω) => X u p.2) (fun t => (hX.measurable t).comp measurable_snd)
      (fun p t => hX.right_continuous p.2 t) _ (measurable_real_toNNReal.comp measurable_fst))))
    (hh.comp (measurable_const.add (measurable_Xp hX))) measurable_const)

lemma measurable_phiH_post (hX : Shared.IsSNLevy P X) (q y : ℝ) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) (D : Ω → ℝ≥0) (hD : Measurable D) :
    Measurable (fun p : ℝ × Ω => phiH q y h p.1 (postPath X (D p.2) p.2)) := by
  unfold phiH
  have hZm : ∀ t, Measurable (fun p : ℝ × Ω => postPath X (D p.2) p.2 t) := fun t =>
    measurable_post_eval hX D hD _ measurable_const
  exact ((measurable_expq q).comp measurable_fst).mul (Measurable.ite
    (measurableSet_lt measurable_const (measurable_const.add (measurable_infQ_gen
      (fun u (p : ℝ × Ω) => postPath X (D p.2) p.2 u) hZm
      (fun p t => post_rc hX (D p.2) p.2 t) _ (measurable_real_toNNReal.comp measurable_fst))))
    (hh.comp (measurable_const.add (measurable_post_eval hX D hD _
      (measurable_real_toNNReal.comp measurable_fst)))) measurable_const)

lemma measurable_lint_r (F : ℝ × Ω → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun ω => ∫⁻ r in Ioi (0 : ℝ), F (r, ω)) :=
  (hF.comp measurable_swap).lintegral_prod_right'

end meas

theorem one_sided_enn {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (Real.exp (v * x)) * Kc P X q v =
      (∫⁻ ω, ENNReal.ofReal (wexp X q v x (Exit.Tminus x X 0 ω) ω) ∂P) * Kc P X q v +
        Lkw P X q x (expv v) := by
  have hXL := hX.isSNLevy
  set T := Exit.Tminus x X 0 with hTdef
  have hT : IsStoppingTime 𝓕 T := S_Tminus_isStoppingTime 𝓕 P X hX x 0
  have hA : MeasurableSet[hT.measurableSpace] {ω | T ω ≠ ⊤} := mset_ne_top hT
  have hAm : MeasurableSet {ω | T ω ≠ ⊤} := mset_of_tau hT hA
  have hTf := measurable_finT 𝓕 T hT
  have hsm := smG 𝓕 P X hX T hT _ hA (fun ω h => h) (Gx q v x) (measurable_Gx q v x)
    (phi0 q v) (measurable_phi0 q v) (measurable_phi0_post hXL q v _ hTf)
    (measurable_phi0_path hXL q v)
  have hK : Kc P X q v = ∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), phi0 q v r (fun u => X u ω)) ∂P := by
    unfold Kc
    exact lintegral_lintegral_swap (f := fun r ω => phi0 q v r (fun u => X u ω))
      (measurable_phi0_path hXL q v).aemeasurable
  have hm1 : Measurable (fun ω => ∫⁻ r in Ioi (0 : ℝ), phiH q x (expv v) r (fun u => X u ω)) :=
    measurable_lint_r _ (measurable_phiH_path hXL q x (measurable_expv v))
  have h2 : ∫⁻ ω, (if T ω ≠ ⊤ then Gx q v x (finT T ω, X (finT T ω) ω) *
        (∫⁻ s in Ioi (0 : ℝ), phi0 q v s (postPath X (finT T ω) ω)) else 0) ∂P =
      ∫⁻ ω in {ω | T ω ≠ ⊤}, Gx q v x (finT T ω, X (finT T ω) ω) *
        (∫⁻ s in Ioi (0 : ℝ), phi0 q v s (postPath X (finT T ω) ω)) ∂P := by
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun ω => ?_
    by_cases h : T ω = ⊤
    · have h' : ω ∉ {ω | T ω ≠ ⊤} := fun hh => hh h
      rw [indicator_of_notMem h', if_neg (not_not.2 h)]
    · have h' : ω ∈ {ω | T ω ≠ ⊤} := h
      rw [indicator_of_mem h', if_pos h]
  have h3 : ∫⁻ ω in {ω | T ω ≠ ⊤}, Gx q v x (finT T ω, X (finT T ω) ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (wexp X q v x (T ω) ω) ∂P := by
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun ω => ?_
    by_cases h : T ω = ⊤
    · have h' : ω ∉ {ω | T ω ≠ ⊤} := fun hh => hh h
      rw [indicator_of_notMem h', h]
      simp [wexp]
    · have h' : ω ∈ {ω | T ω ≠ ⊤} := h
      rw [indicator_of_mem h']
      obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.1 h
      rw [finT_eq T ω τ hτ.symm, ← hτ]
      rfl
  rw [hK, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_congr fun ω => omega_split hXL hx ω, lintegral_add_left hm1, h2, hsm, h3, add_comm]
  unfold Kc at hK
  rw [← hK]
  rfl

lemma wexp_eq_ite {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q v x : ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    wexp X q v x (τ ω) ω = if τ ω = ⊤ then 0 else
      Real.exp (-q * (finT τ ω : ℝ) + v * (x + X (finT τ ω) ω)) := by
  by_cases h : τ ω = ⊤
  · rw [if_pos h, h]; rfl
  · rw [if_neg h]
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
    rw [finT_eq τ ω t ht.symm, ← ht]; rfl

lemma measurable_wexp {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (q v x : ℝ) :
    Measurable (fun ω => wexp X q v x (τ ω) ω) := by
  have hf := measurable_finT 𝓕 τ hτ
  have hXT : Measurable (fun ω => X (finT τ ω) ω) :=
    Canadized.ETA.measurable_eval X hX.measurable (fun ω t => hX.right_continuous ω t) _ hf
  have hs : MeasurableSet {ω | τ ω = ⊤} := by
    have h1 : {ω | τ ω = ⊤} = {ω | τ ω ≠ ⊤}ᶜ := by ext; simp
    rw [h1]; exact (mset_of_tau hτ (mset_ne_top hτ)).compl
  rw [show (fun ω => wexp X q v x (τ ω) ω) = fun ω => if τ ω = ⊤ then 0 else
      Real.exp (-q * (finT τ ω : ℝ) + v * (x + X (finT τ ω) ω)) from
    funext fun ω => wexp_eq_ite X q v x τ ω]
  exact Measurable.ite hs measurable_const (Real.measurable_exp.comp
    ((measurable_const.mul (measurable_coe_nnreal_real.comp hf)).add
      (measurable_const.mul (measurable_const.add hXT))))

lemma wexp_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {q v x a : ℝ} (hq : 0 ≤ q) (hv : 0 ≤ v) (ω : Ω) :
    0 ≤ wexp X q v x (Exit.Tminus x X a ω) ω ∧
      wexp X q v x (Exit.Tminus x X a ω) ω ≤ Real.exp (v * a) := by
  by_cases h : Exit.Tminus x X a ω = ⊤
  · rw [h]; exact ⟨le_rfl, (Real.exp_pos _).le⟩
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
    have hle := S_Tminus_le hX x a ω t ht.symm
    rw [← ht]
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hle hv, mul_nonneg hq t.coe_nonneg]

theorem S_one_sided_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v x : ℝ} (hq : 0 < q) (hv0 : 0 ≤ v) (hvk : v < kap P X q) (hx : 0 < x) :
    Integrable (fun ω => wexp X q v x (Exit.Tminus x X 0 ω) ω) P ∧
    ∫ ω, wexp X q v x (Exit.Tminus x X 0 ω) ω ∂P =
      ZZ P X q v x - (q - Shared.psi P X v) / (kap P X q - v) * WW P X q x := by
  have hXL := hX.isSNLevy
  have hT := S_Tminus_isStoppingTime 𝓕 P X hX x 0
  have hmeas := measurable_wexp 𝓕 hXL _ hT q v x
  have hbd : ∀ ω, 0 ≤ wexp X q v x (Exit.Tminus x X 0 ω) ω ∧
      wexp X q v x (Exit.Tminus x X 0 ω) ω ≤ Real.exp (v * 0) :=
    fun ω => wexp_bound hXL hq.le hv0 ω
  have hint : Integrable (fun ω => wexp X q v x (Exit.Tminus x X 0 ω) ω) P :=
    Integrable.mono' (integrable_const (Real.exp (v * 0))) hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hbd ω).1]; exact (hbd ω).2)
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (hbd ω).1)
    hmeas.aestronglyMeasurable]
  set E := ∫⁻ ω, ENNReal.ofReal (wexp X q v x (Exit.Tminus x X 0 ω) ω) ∂P with hEdef
  have hE : E ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ω, ENNReal.ofReal (Real.exp (v * 0)) ∂P) ?_
      (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hbd ω).2)
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top
  have h1 := one_sided_enn 𝓕 P X hX (q := q) (v := v) hx
  rw [Kc_eq 𝓕 P X hX hq hv0 hvk, Lk_exp 𝓕 P X hX hq hvk hx] at h1
  have h2 := ibp 𝓕 P X hX (x := x) hq hvk
  have hZ := ZZ_int 𝓕 P X hX hq hvk hx
  have hκ := kap_pos 𝓕 P X hX hq
  have hψ : Shared.psi P X v < q := (psi_lt_iff 𝓕 P X hX hq hv0).2 hvk
  have hW : WW P X q x = kap P X q * Real.exp (kap P X q * x) * (Gq P X q x).toReal := by
    rw [show WW P X q x = Shared.W P X 0 q x from rfl, W_eq_Wq 𝓕 P X hX hq]
    unfold Wq; rw [if_neg (not_le.2 hx)]
  set κ := kap P X q with hκdef
  set ψ := Shared.psi P X v with hψdef
  set α := κ - v with hαdef
  have hα : 0 < α := by rw [hαdef]; linarith
  set J := ∫⁻ u in Ioc 0 x, ENNReal.ofReal (α * Real.exp (α * u)) * Gq P X q u
    with hJdef
  have hG := Gq_ne_top 𝓕 P X hX hq x
  have hfin : J + Hv P X q v x ≠ ⊤ := by
    rw [← h2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG
  have hJ : J ≠ ⊤ := fun h => hfin (by rw [h, top_add])
  have hH : Hv P X q v x ≠ ⊤ := fun h => hfin (by rw [h, add_top])
  have r1 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hE ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hκ.le (Real.exp_pos _).le)
      (inv_nonneg.2 hα.le))] at r1
  have r2 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_add hJ hH, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    at r2
  have hexp : Real.exp (κ * x) = Real.exp (v * x) * Real.exp (α * x) := by
    rw [← Real.exp_add]; congr 1; rw [hαdef]; ring
  have hc : (q - ψ)⁻¹ * (q - ψ) = 1 := inv_mul_cancel₀ (by linarith)
  unfold ZZ
  rw [hZ, hW]
  linear_combination (-(E.toReal - Real.exp (v * x))) * hc + (-(q - ψ)) * r1 +
    ((q - ψ) * κ * α⁻¹ * Real.exp (v * x)) * r2 +
    ((q - ψ) / α * κ * (Gq P X q x).toReal) * hexp

theorem Gq_pos {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q x : ℝ} (hq : 0 < q) (hx : 0 < x) : Gq P X q x ≠ 0 := by
  have hXL := hX.isSNLevy
  have := nuq_finite hq
  have hYm := measurable_Ynr hXL
  set S := {p : ℝ × Ω | -Ynr X p ≤ x} with hSdef
  have hS : MeasurableSet S := measurableSet_le hYm.neg measurable_const
  have hsec : ∀ ω, nuq q ((fun t => (t, ω)) ⁻¹' S) ≠ 0 := by
    intro ω
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hXL.right_continuous ω 0) (x / 2)
      (by linarith)
    have hsub : Ioo 0 δ ⊆ (fun t => (t, ω)) ⁻¹' S := by
      intro t ht
      simp only [mem_preimage, hSdef, mem_setOf_eq]
      have hb : ∀ u : ℝ≥0, u ≤ Real.toNNReal t → |X u ω| < x / 2 := by
        intro u hu
        have hu' : (u : ℝ) < δ := by
          have := NNReal.coe_le_coe.2 hu
          rw [Real.coe_toNNReal _ ht.1.le] at this; linarith [ht.2]
        have := hδ' (show u ∈ Ici (0 : ℝ≥0) by simp) (by
          rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg u.coe_nonneg]; exact hu')
        rwa [Real.dist_eq, hXL.start_zero ω, sub_zero] at this
      have h1 : sSup ((fun u => X u ω) '' Iic (Real.toNNReal t)) ≤ x / 2 :=
        csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ (by
          rintro _ ⟨u, hu, rfl⟩; exact (le_abs_self _).trans (hb u hu).le)
      have h2 := hb (Real.toNNReal t) le_rfl
      unfold Ynr
      simp only
      rw [abs_lt] at h2
      linarith
    intro h0
    have h1 := measure_mono_null hsub h0
    rw [withDensity_apply_eq_zero' (by fun_prop)] at h1
    have h2 : {s : ℝ | ENNReal.ofReal (Real.exp (-(q * s))) ≠ 0} ∩ Ioo 0 δ = Ioo 0 δ := by
      ext s; simp [Real.exp_pos]
    rw [h2, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 Ioo_subset_Ioi_self, Real.volume_Ioo] at h1
    simp at h1; linarith
  intro h0
  unfold Gq at h0
  have hfm : Measurable (fun p : ℝ × Ω =>
      if -Ynr X p ≤ x then ENNReal.ofReal (Real.exp (kap P X q * Ynr X p)) else 0) :=
    Measurable.ite hS (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul hYm))) measurable_const
  rw [lintegral_eq_zero_iff hfm] at h0
  have hS0 : (nuq q).prod P S = 0 := by
    refine measure_mono_null (fun p hp => ?_) (ae_iff.1 h0)
    simp only [mem_setOf_eq, Pi.zero_apply]
    rw [if_pos (show -Ynr X p ≤ x from hp)]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [Measure.prod_apply_symm hS, lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)]
    at hS0
  obtain ⟨ω, hω⟩ := hS0.exists
  exact hsec ω hω

lemma disc_inj (T T' : WithTop ℝ≥0) (h : Exit.discount 1 T = Exit.discount 1 T') : T = T' := by
  induction T using WithTop.recTopCoe with
  | top =>
    induction T' using WithTop.recTopCoe with
    | top => rfl
    | coe t' =>
      exfalso; change (0 : ℝ) = Real.exp (-1 * (t' : ℝ)) at h
      exact (Real.exp_pos _).ne' h.symm
  | coe t =>
    induction T' using WithTop.recTopCoe with
    | top =>
      exfalso; change Real.exp (-1 * (t : ℝ)) = 0 at h
      exact (Real.exp_pos _).ne' h
    | coe t' =>
      change Real.exp (-1 * (t : ℝ)) = Real.exp (-1 * (t' : ℝ)) at h
      have := Real.exp_injective h
      congr 1; exact NNReal.coe_injective (by linarith)

lemma disc_nonneg (q : ℝ) (T : WithTop ℝ≥0) : 0 ≤ Exit.discount q T := by
  induction T using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe t => exact (Real.exp_pos _).le

lemma disc_anti {q : ℝ} (hq : 0 ≤ q) {T T' : WithTop ℝ≥0} (h : T ≤ T') :
    Exit.discount q T' ≤ Exit.discount q T := by
  induction T' using WithTop.recTopCoe with
  | top => exact disc_nonneg q T
  | coe t' =>
    induction T using WithTop.recTopCoe with
    | top => exact absurd h (not_le.2 (WithTop.coe_lt_top t'))
    | coe t =>
      have ht : (t : ℝ) ≤ t' := by exact_mod_cast WithTop.coe_le_coe.1 h
      change Real.exp (-q * (t' : ℝ)) ≤ Real.exp (-q * (t : ℝ))
      exact Real.exp_le_exp.2 (by nlinarith)

lemma iInf_coe_of_nonempty (S : Set ℝ≥0) (hS : S.Nonempty) :
    (⨅ t ∈ S, (t : WithTop ℝ≥0)) = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
  rw [← sInf_image, WithTop.coe_sInf' hS (OrderBot.bddBelow S)]

lemma Tplus_le_Sup' {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (hX0 : ∀ ω, X 0 ω = 0) {y b : ℝ}
    (hyb : y < b) (ω : Ω) : Exit.Tplus y X b ω ≤ Sup' X (b - y) ω := by
  unfold Sup'
  split_ifs with hex
  · unfold Exit.Tplus Markov92562e40.pass
    have hne : {t | b - y < X t ω}.Nonempty := hex
    rw [← iInf_coe_of_nonempty _ hne]
    refine biInf_mono fun t (ht : b - y < X t ω) => ?_
    refine ⟨?_, by linarith⟩
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h | h
    · rw [← h, hX0] at ht; linarith
    · exact h
  · exact le_top

lemma disc_Sup'_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q c : ℝ) (ω : Ω) :
    ENNReal.ofReal (Exit.discount q (Sup' X c ω)) =
      {ω | ∃ t, c < X t ω}.indicator (expPass X q c) ω := by
  unfold Sup'
  split_ifs with hex
  · rw [indicator_of_mem (show ω ∈ {ω | ∃ t, c < X t ω} from hex)]
    unfold expPass
    change ENNReal.ofReal (Real.exp (-q * _)) = _
    congr 2; ring
  · rw [indicator_of_notMem (show ω ∉ {ω | ∃ t, c < X t ω} from hex)]
    exact ENNReal.ofReal_zero

theorem Tplus_ae {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {y b : ℝ} (hyb : y < b) : ∀ᵐ ω ∂P, Exit.Tplus y X b ω = Sup' X (b - y) ω := by
  have hXL := hX.isSNLevy
  have hc : 0 < b - y := by linarith
  have hup := S_up_laplace 𝓕 P X hX one_pos hyb
  have hI : Integrable (fun ω => Exit.discount 1 (Exit.Tplus y X b ω)) P := by
    by_contra h
    rw [integral_undef h] at hup
    exact (Real.exp_pos _).ne' hup.symm
  have hlow : ∀ ω, ENNReal.ofReal (Exit.discount 1 (Sup' X (b - y) ω)) ≤
      ENNReal.ofReal (Exit.discount 1 (Exit.Tplus y X b ω)) := fun ω =>
    ENNReal.ofReal_le_ofReal (disc_anti zero_le_one (Tplus_le_Sup' hXL.start_zero hyb ω))
  have hlS : ∫⁻ ω, ENNReal.ofReal (Exit.discount 1 (Sup' X (b - y) ω)) ∂P =
      ENNReal.ofReal (Real.exp (-(kap P X 1 * (b - y)))) := by
    rw [lintegral_congr fun ω => disc_Sup'_eq X 1 (b - y) ω,
      lintegral_indicator (measurableSet_exceeds hXL (b - y)),
      laplace_rpow 𝓕 P X hX zero_le_one hc, laplace_eq_kap 𝓕 P X hX zero_le_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hc.le, ← Real.exp_mul]
    congr 2; ring
  have hlT : ∫⁻ ω, ENNReal.ofReal (Exit.discount 1 (Exit.Tplus y X b ω)) ∂P =
      ENNReal.ofReal (Real.exp (-(kap P X 1 * (b - y)))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun ω => disc_nonneg _ _), hup]
  have hae := ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hlow)
    (by rw [hlS]; exact ENNReal.ofReal_ne_top) hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (by rw [hlS, hlT])
  filter_upwards [hae] with ω hω
  have := (ENNReal.ofReal_eq_ofReal_iff (disc_nonneg _ _) (disc_nonneg _ _)).1 hω
  exact (disc_inj _ _ this).symm

section pw
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

omit [MeasurableSpace Ω] in
lemma shift_phi0 (q v y : ℝ) (ω : Ω) (d : ℝ≥0) :
    Gx q v y (d, X d ω) * (∫⁻ s in Ioi (0 : ℝ), phi0 q v s (postPath X d ω)) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (v * y)) * phi0 q v (s + d) (fun u => X u ω) := by
  rw [← lintegral_const_mul' _ _ (by unfold Gx; exact ENNReal.ofReal_ne_top)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [phi0, Gx, postPath, toNNReal_add_coe hs d]
  rw [e3, e3]; congr 2; ring

lemma phiH_expv_eq (hX : Shared.IsSNLevy P X) {q v y : ℝ} (hy : 0 < y) (ω : Ω) (r : ℝ) :
    phiH q y (expv v) r (fun u => X u ω) =
      if ((Real.toNNReal r : ℝ≥0) : WithTop ℝ≥0) < Exit.Tminus y X 0 ω then
        ENNReal.ofReal (Real.exp (v * y)) * phi0 q v r (fun u => X u ω) else 0 := by
  by_cases hc : 0 < y + infQ (fun u => X u ω) (Real.toNNReal r)
  · rw [if_pos ((lt_Tminus_iff' hX hy ω _).2 hc)]
    simp only [phi0, phiH, expv, if_pos hc]
    rw [e3, ofReal_exp_mul]; congr 2; ring
  · rw [if_neg (fun h => hc ((lt_Tminus_iff' hX hy ω _).1 h))]
    simp only [phiH, if_neg hc, mul_zero]

lemma phiH_shift (hX : Shared.IsSNLevy P X) {q y b : ℝ} (hy : 0 < y) (h : ℝ → ℝ≥0∞) (ω : Ω)
    (d : ℝ≥0) (hd : y + X d ω = b) (hdT : (d : WithTop ℝ≥0) < Exit.Tminus y X 0 ω)
    {s : ℝ} (hs : 0 < s) :
    phiH q y h (s + d) (fun u => X u ω) =
      ENNReal.ofReal (Real.exp (-(q * d))) * phiH q b h s (postPath X d ω) := by
  have hd' := (lt_Tminus_iff ω (hX.right_continuous ω) (hX.start_zero ω) hy d).1 hdT
  unfold phiH
  rw [toNNReal_add_coe hs d]
  have hiff : 0 < y + infQ (fun u => X u ω) (d + Real.toNNReal s) ↔
      0 < b + infQ (postPath X d ω) (Real.toNNReal s) := by
    rw [← lt_Tminus_iff' hX hy ω, ← infQ_pos_iff _ (post_rc hX d ω) (post_ls hX d ω) b _
      (post_bdd hX d ω _), lt_Tminus_iff ω (hX.right_continuous ω) (hX.start_zero ω) hy]
    constructor
    · intro h u hu
      have := h (d + u) ⟨zero_le, (add_le_add_iff_left d).2 hu.2⟩
      unfold postPath; linarith
    · intro h u hu
      by_cases hud : u ≤ d
      · exact hd' u ⟨zero_le, hud⟩
      · push Not at hud
        have := h (u - d) ⟨zero_le, tsub_le_iff_left.2 hu.2⟩
        unfold postPath at this
        rw [add_tsub_cancel_of_le hud.le] at this
        linarith
  have hval : y + X (d + Real.toNNReal s) ω = b + postPath X d ω (Real.toNNReal s) := by
    unfold postPath; linarith
  by_cases hc : 0 < b + infQ (postPath X d ω) (Real.toNNReal s)
  · rw [if_pos (hiff.2 hc), if_pos hc, hval, ← mul_assoc, ofReal_exp_mul]
    congr 3; ring
  · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc, mul_zero, mul_zero, mul_zero]

lemma phiH_zero_after (hX : Shared.IsSNLevy P X) {q y : ℝ} (hy : 0 < y) (h : ℝ → ℝ≥0∞) (ω : Ω)
    (d : ℝ≥0) (hTd : Exit.Tminus y X 0 ω ≤ (d : WithTop ℝ≥0)) {s : ℝ} (hs : 0 < s) :
    phiH q y h (s + d) (fun u => X u ω) = 0 := by
  have hn : ¬ ((Real.toNNReal (s + d) : ℝ≥0) : WithTop ℝ≥0) < Exit.Tminus y X 0 ω := by
    rw [toNNReal_add_coe hs d]
    intro hlt
    exact absurd (hlt.trans_le hTd) (not_lt.2 (WithTop.coe_le_coe.2 le_self_add))
  simp only [phiH, if_neg (fun h => hn ((lt_Tminus_iff' hX hy ω _).2 h)), mul_zero]

lemma le_Sup'_val (hX : Shared.IsSNLevy P X) {c : ℝ} (hc : 0 ≤ c) (ω : Ω) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) ≤ Sup' X c ω) : X t ω ≤ c := by
  rcases eq_or_lt_of_le ht with h | h
  · exact (Sup'_creep hX hc ω t h.symm).le
  · exact lt_Sup' X c ω t h

lemma up_omega (hX : Shared.IsSNLevy P X) {q y b : ℝ} (hy : 0 < y) (hyb : y < b) (ω : Ω) :
    ∫⁻ r in Ioi (0 : ℝ), phiH q y (indb b) r (fun u => X u ω) =
      if Sup' X (b - y) ω < Exit.Tminus y X 0 ω then
        ENNReal.ofReal (Real.exp (-(q * (finT (Sup' X (b - y)) ω : ℝ)))) *
          (∫⁻ s in Ioi (0 : ℝ), phiH q b (indb b) s (postPath X (finT (Sup' X (b - y)) ω) ω))
      else 0 := by
  have hc : 0 ≤ b - y := by linarith
  have hzero : ∀ r : ℝ, ((Real.toNNReal r : ℝ≥0) : WithTop ℝ≥0) ≤ Sup' X (b - y) ω →
      phiH q y (indb b) r (fun u => X u ω) = 0 := by
    intro r hr
    have := le_Sup'_val hX hc ω _ hr
    have h2 : indb b (y + X (Real.toNNReal r) ω) = 0 := by
      simp only [indb]; rw [if_neg (by linarith)]
    simp only [phiH, h2, ite_self, mul_zero]
  by_cases hσ : Sup' X (b - y) ω = ⊤
  · rw [if_neg (by rw [hσ]; exact not_top_lt)]
    calc _ = ∫⁻ r in Ioi (0 : ℝ), (0 : ℝ≥0∞) :=
          setLIntegral_congr_fun measurableSet_Ioi (fun r _ => hzero r (by rw [hσ]; exact le_top))
      _ = 0 := lintegral_zero
  · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 hσ
    rw [finT_eq _ ω d hd.symm, lint_split d]
    have h1 : ∫⁻ r in Ioi (0 : ℝ),
        (if r < (d : ℝ) then phiH q y (indb b) r (fun u => X u ω) else 0) = 0 := by
      calc _ = ∫⁻ r in Ioi (0 : ℝ), (0 : ℝ≥0∞) :=
            setLIntegral_congr_fun measurableSet_Ioi (fun r hr => by
              by_cases hrd : r < d
              · rw [if_pos hrd]
                refine hzero r ?_
                rw [← hd]
                refine WithTop.coe_le_coe.2 ?_
                rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_of_lt hr)]
                exact hrd.le
              · rw [if_neg hrd])
        _ = 0 := lintegral_zero
    rw [h1, zero_add]
    have hXd : y + X d ω = b := by have := Sup'_creep hX hc ω d hd.symm; linarith
    by_cases hdT : Sup' X (b - y) ω < Exit.Tminus y X 0 ω
    · rw [if_pos hdT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [← hd] at hdT
      exact setLIntegral_congr_fun measurableSet_Ioi (fun s hs => phiH_shift hX hy _ ω d hXd hdT hs)
    · rw [if_neg hdT]
      rw [← hd, not_lt] at hdT
      calc _ = ∫⁻ s in Ioi (0 : ℝ), (0 : ℝ≥0∞) :=
            setLIntegral_congr_fun measurableSet_Ioi (fun s hs => phiH_zero_after hX hy _ ω d hdT hs)
        _ = 0 := lintegral_zero

lemma down_omega (hX : Shared.IsSNLevy P X) {q v y b : ℝ} (hy : 0 < y) (hyb : y < b) (ω : Ω)
    (hB : Sup' X (b - y) ω < Exit.Tminus y X 0 ω) :
    Gx q v y (finT (Sup' X (b - y)) ω, X (finT (Sup' X (b - y)) ω) ω) *
        (∫⁻ s in Ioi (0 : ℝ), phi0 q v s (postPath X (finT (Sup' X (b - y)) ω) ω)) =
      ENNReal.ofReal (Real.exp (-(q * (finT (Sup' X (b - y)) ω : ℝ)))) *
          (∫⁻ s in Ioi (0 : ℝ), phiH q b (expv v) s (postPath X (finT (Sup' X (b - y)) ω) ω)) +
        (if Exit.Tminus y X 0 ω ≠ ⊤ then
          Gx q v y (finT (Exit.Tminus y X 0) ω, X (finT (Exit.Tminus y X 0) ω) ω) *
            (∫⁻ s in Ioi (0 : ℝ), phi0 q v s (postPath X (finT (Exit.Tminus y X 0) ω) ω))
          else 0) := by
  have hc : 0 ≤ b - y := by linarith
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hB)
  have hXd : y + X d ω = b := by have := Sup'_creep hX hc ω d hd.symm; linarith
  rw [finT_eq _ ω d hd.symm, shift_phi0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← hd] at hB
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun s hs => (phiH_shift hX hy (expv v) ω d hXd hB hs).symm)]
  by_cases hT : Exit.Tminus y X 0 ω = ⊤
  · rw [if_neg (not_not.2 hT), add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    rw [phiH_expv_eq hX hy, hT, if_pos (WithTop.coe_lt_top _)]
  · rw [if_pos hT]
    obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.1 hT
    have hdτ : d < τ := by rw [← hτ] at hB; exact WithTop.coe_lt_coe.1 hB
    rw [finT_eq _ ω τ hτ.symm, shift_phi0,
      lint_split (τ - d) (fun s => ENNReal.ofReal (Real.exp (v * y)) * phi0 q v (s + d) (fun u => X u ω))]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
      rw [phiH_expv_eq hX hy, ← hτ]
      have hiff : s < ((τ - d : ℝ≥0) : ℝ) ↔
          ((Real.toNNReal (s + d) : ℝ≥0) : WithTop ℝ≥0) < (τ : WithTop ℝ≥0) := by
        rw [toNNReal_add_coe hs d, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_sub hdτ.le,
          NNReal.coe_add, Real.coe_toNNReal _ hs.le]
        constructor <;> intro h <;> linarith
      by_cases h1 : s < ((τ - d : ℝ≥0) : ℝ)
      · rw [if_pos h1, if_pos (hiff.1 h1)]
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h))]
    · refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
      have : s + ((τ - d : ℝ≥0) : ℝ) + (d : ℝ) = s + τ := by
        rw [NNReal.coe_sub hdτ.le]; ring
      simp only [this]

end pw

lemma lint_ite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (p : Ω → Prop) [DecidablePred p]
    (hA : MeasurableSet {ω | p ω}) (F : Ω → ℝ≥0∞) :
    ∫⁻ ω, (if p ω then F ω else 0) ∂P = ∫⁻ ω in {ω | p ω}, F ω ∂P := by
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun ω => ?_
  by_cases h : p ω
  · rw [if_pos h, indicator_of_mem (show ω ∈ {ω | p ω} from h)]
  · rw [if_neg h, indicator_of_notMem (show ω ∉ {ω | p ω} from h)]

lemma lt_mem_left {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {τ π : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hπ : IsStoppingTime 𝓕 π) :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω < π ω} := by
  have := (hπ.measurableSet_stopping_time_le hτ).compl
  convert this using 1
  ext ω; simp

lemma lt_mem_right {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {τ π : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hπ : IsStoppingTime 𝓕 π) :
    MeasurableSet[hπ.measurableSpace] {ω | τ ω < π ω} := by
  have := (hπ.measurableSet_le_stopping_time hτ).compl
  convert this using 1
  ext ω; simp

theorem up_enn {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q y b : ℝ} (hy : 0 < y) (hyb : y < b) :
    Lkw P X q y (indb b) =
      (∫⁻ ω in {ω | Sup' X (b - y) ω < Exit.Tminus y X 0 ω},
        ENNReal.ofReal (Real.exp (-(q * (finT (Sup' X (b - y)) ω : ℝ)))) ∂P) *
        Lkw P X q b (indb b) := by
  have hXL := hX.isSNLevy
  have hσ := Sup'_isStoppingTime 𝓕 P X hX (b - y)
  have hT := S_Tminus_isStoppingTime 𝓕 P X hX y 0
  have hB := lt_mem_left hσ hT
  have hBm := mset_of_tau hσ hB
  have hσf := measurable_finT 𝓕 _ hσ
  have hsm := smG 𝓕 P X hX _ hσ _ hB (fun ω h => ne_top_of_lt h)
    (fun z : ℝ≥0 × ℝ => ENNReal.ofReal (Real.exp (-(q * (z.1 : ℝ))))) (by fun_prop)
    (phiH q b (indb b)) (measurable_phiH q b (measurable_indb b))
    (measurable_phiH_post hXL q b (measurable_indb b) _ hσf)
    (measurable_phiH_path hXL q b (measurable_indb b))
  beta_reduce at hsm
  unfold Lkw
  rw [lintegral_congr fun ω => up_omega hXL hy hyb ω,
    lint_ite (fun ω => Sup' X (b - y) ω < Exit.Tminus y X 0 ω) hBm, hsm]
  congr 1
  exact lintegral_lintegral_swap (f := fun r ω => phiH q b (indb b) r (fun u => X u ω))
    (measurable_phiH_path hXL q b (measurable_indb b)).aemeasurable

theorem down_enn {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v y b : ℝ} (hy : 0 < y) (hyb : y < b) :
    ENNReal.ofReal (Real.exp (v * b)) *
        (∫⁻ ω in {ω | Sup' X (b - y) ω < Exit.Tminus y X 0 ω},
          ENNReal.ofReal (Real.exp (-(q * (finT (Sup' X (b - y)) ω : ℝ)))) ∂P) * Kc P X q v =
      (∫⁻ ω in {ω | Sup' X (b - y) ω < Exit.Tminus y X 0 ω},
          ENNReal.ofReal (Real.exp (-(q * (finT (Sup' X (b - y)) ω : ℝ)))) ∂P) *
          Lkw P X q b (expv v) +
        (∫⁻ ω in {ω | Exit.Tminus y X 0 ω ≠ ⊤} ∩ {ω | Sup' X (b - y) ω < Exit.Tminus y X 0 ω},
          Gx q v y (finT (Exit.Tminus y X 0) ω, X (finT (Exit.Tminus y X 0) ω) ω) ∂P) *
          Kc P X q v := by
  have hXL := hX.isSNLevy
  have hc : 0 ≤ b - y := by linarith
  set σ := Sup' X (b - y) with hσdef
  set T := Exit.Tminus y X 0 with hTdef
  have hσ : IsStoppingTime 𝓕 σ := Sup'_isStoppingTime 𝓕 P X hX (b - y)
  have hT : IsStoppingTime 𝓕 T := S_Tminus_isStoppingTime 𝓕 P X hX y 0
  have hB := lt_mem_left hσ hT
  have hBm := mset_of_tau hσ hB
  have hTm : MeasurableSet {ω | T ω ≠ ⊤} := mset_of_tau hT (mset_ne_top hT)
  have hA3 : MeasurableSet[hT.measurableSpace] ({ω | T ω ≠ ⊤} ∩ {ω | σ ω < T ω}) :=
    (mset_ne_top hT).inter (lt_mem_right hσ hT)
  have hσf := measurable_finT 𝓕 _ hσ
  have hTf := measurable_finT 𝓕 _ hT
  have hsm1 := smG 𝓕 P X hX _ hσ _ hB (fun ω h => ne_top_of_lt h) (Gx q v y) (measurable_Gx q v y)
    (phi0 q v) (measurable_phi0 q v) (measurable_phi0_post hXL q v _ hσf)
    (measurable_phi0_path hXL q v)
  have hsm2 := smG 𝓕 P X hX _ hσ _ hB (fun ω h => ne_top_of_lt h)
    (fun z : ℝ≥0 × ℝ => ENNReal.ofReal (Real.exp (-(q * (z.1 : ℝ))))) (by fun_prop)
    (phiH q b (expv v)) (measurable_phiH q b (measurable_expv v))
    (measurable_phiH_post hXL q b (measurable_expv v) _ hσf)
    (measurable_phiH_path hXL q b (measurable_expv v))
  beta_reduce at hsm2
  have hsm3 := smG 𝓕 P X hX _ hT _ hA3 (fun ω h => h.1) (Gx q v y) (measurable_Gx q v y)
    (phi0 q v) (measurable_phi0 q v) (measurable_phi0_post hXL q v _ hTf)
    (measurable_phi0_path hXL q v)
  have hGσ : ∫⁻ ω in {ω | σ ω < T ω}, Gx q v y (finT σ ω, X (finT σ ω) ω) ∂P =
      ENNReal.ofReal (Real.exp (v * b)) *
        ∫⁻ ω in {ω | σ ω < T ω}, ENNReal.ofReal (Real.exp (-(q * (finT σ ω : ℝ)))) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hBm (fun ω hω => ?_)
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (show σ ω < T ω from hω))
    have hXd : y + X d ω = b := by have := Sup'_creep hXL hc ω d hd.symm; linarith
    rw [finT_eq _ ω d hd.symm]
    unfold Gx
    rw [hXd, ofReal_exp_mul]; congr 2; ring
  have hmeas : Measurable (fun ω => ENNReal.ofReal (Real.exp (-(q * (finT σ ω : ℝ)))) *
      (∫⁻ s in Ioi (0 : ℝ), phiH q b (expv v) s (postPath X (finT σ ω) ω))) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_coe_nnreal_real.comp hσf)).neg)).mul
      (measurable_lint_r _ (measurable_phiH_post hXL q b (measurable_expv v) _ hσf))
  calc ENNReal.ofReal (Real.exp (v * b)) *
        (∫⁻ ω in {ω | σ ω < T ω}, ENNReal.ofReal (Real.exp (-(q * (finT σ ω : ℝ)))) ∂P) *
          Kc P X q v
      = (∫⁻ ω in {ω | σ ω < T ω}, Gx q v y (finT σ ω, X (finT σ ω) ω) ∂P) * Kc P X q v := by
        rw [hGσ]
    _ = ∫⁻ ω in {ω | σ ω < T ω}, Gx q v y (finT σ ω, X (finT σ ω) ω) *
          (∫⁻ s in Ioi (0 : ℝ), phi0 q v s (postPath X (finT σ ω) ω)) ∂P := hsm1.symm
    _ = ∫⁻ ω in {ω | σ ω < T ω}, (ENNReal.ofReal (Real.exp (-(q * (finT σ ω : ℝ)))) *
          (∫⁻ s in Ioi (0 : ℝ), phiH q b (expv v) s (postPath X (finT σ ω) ω)) +
        (if T ω ≠ ⊤ then Gx q v y (finT T ω, X (finT T ω) ω) *
            (∫⁻ s in Ioi (0 : ℝ), phi0 q v s (postPath X (finT T ω) ω)) else 0)) ∂P :=
        setLIntegral_congr_fun hBm (fun ω hω => down_omega hXL hy hyb ω hω)
    _ = _ := by
        rw [lintegral_add_left hmeas, hsm2,
          lint_ite (P := P.restrict {ω | σ ω < T ω}) (fun ω => T ω ≠ ⊤) hTm,
          Measure.restrict_restrict hTm, hsm3]
        congr 2
        exact lintegral_lintegral_swap (f := fun r ω => phiH q b (expv v) r (fun u => X u ω))
          (measurable_phiH_path hXL q b (measurable_expv v)).aemeasurable

lemma setLint_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Set Ω) (f : Ω → ℝ≥0∞) (hf : ∀ ω, f ω ≤ 1) : ∫⁻ ω in A, f ω ∂P ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _ω in A, (1 : ℝ≥0∞) ∂P) ?_ (lintegral_mono hf)
  rw [setLIntegral_const, one_mul]
  exact measure_ne_top _ _

lemma exp_fin_le_one {q : ℝ} (hq : 0 ≤ q) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(q * (t : ℝ)))) ≤ 1 := by
  rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
  have := mul_nonneg hq t.coe_nonneg; linarith

lemma WW_pos_eq {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q z : ℝ} (hq : 0 < q) (hz : 0 < z) :
    WW P X q z = kap P X q * Real.exp (kap P X q * z) * (Gq P X q z).toReal := by
  rw [show WW P X q z = Shared.W P X 0 q z from rfl, W_eq_Wq 𝓕 P X hX hq]
  unfold Wq; rw [if_neg (not_le.2 hz)]

lemma Gq_toReal_pos {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q z : ℝ} (hq : 0 < q) (hz : 0 < z) : 0 < (Gq P X q z).toReal :=
  ENNReal.toReal_pos (Gq_pos 𝓕 P X hX hq hz) (Gq_ne_top 𝓕 P X hX hq z)

theorem U_val {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q y b : ℝ} (hq : 0 < q) (hy : 0 < y) (hyb : y < b) :
    (∫⁻ ω in {ω | Sup' X (b - y) ω < Exit.Tminus y X 0 ω},
        ENNReal.ofReal (Real.exp (-(q * (finT (Sup' X (b - y)) ω : ℝ)))) ∂P).toReal =
      WW P X q y / WW P X q b := by
  have hb : 0 < b := hy.trans hyb
  have h := up_enn 𝓕 P X hX (q := q) hy hyb
  rw [Lk_ind 𝓕 P X hX hq hy hyb.le, Lk_ind 𝓕 P X hX hq hb le_rfl] at h
  set U := ∫⁻ ω in {ω | Sup' X (b - y) ω < Exit.Tminus y X 0 ω},
        ENNReal.ofReal (Real.exp (-(q * (finT (Sup' X (b - y)) ω : ℝ)))) ∂P with hUdef
  have hU : U ≠ ⊤ := setLint_le_one _ _ fun ω => exp_fin_le_one hq.le _
  have r := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at r
  rw [WW_pos_eq 𝓕 P X hX hq hy, WW_pos_eq 𝓕 P X hX hq hb]
  have hκ := kap_pos 𝓕 P X hX hq
  have hgb := Gq_toReal_pos 𝓕 P X hX hq hb
  have hexp : Real.exp (-(kap P X q * b)) * Real.exp (kap P X q * b) = 1 := by
    rw [← Real.exp_add]; simp
  rw [eq_div_iff (by positivity)]
  linear_combination (-(kap P X q) * Real.exp (kap P X q * b)) * r +
    (kap P X q * Real.exp (kap P X q * y) * (Gq P X q y).toReal -
      U.toReal * kap P X q * Real.exp (kap P X q * b) * (Gq P X q b).toReal) * hexp

theorem up_real {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q y b : ℝ} (hq : 0 < q) (hy : 0 < y) (hyb : y < b) :
    Integrable (fun ω => if Exit.Tplus y X b ω < Exit.Tminus y X 0 ω
      then Exit.discount q (Exit.Tplus y X b ω) else 0) P ∧
    ∫ ω, (if Exit.Tplus y X b ω < Exit.Tminus y X 0 ω
      then Exit.discount q (Exit.Tplus y X b ω) else 0) ∂P = WW P X q y / WW P X q b := by
  set σ := Sup' X (b - y) with hσdef
  set T := Exit.Tminus y X 0 with hTdef
  have hσ : IsStoppingTime 𝓕 σ := Sup'_isStoppingTime 𝓕 P X hX (b - y)
  have hT : IsStoppingTime 𝓕 T := S_Tminus_isStoppingTime 𝓕 P X hX y 0
  have hBm : MeasurableSet {ω | σ ω < T ω} := mset_of_tau hσ (lt_mem_left hσ hT)
  have hσf := measurable_finT 𝓕 _ hσ
  set g : Ω → ℝ := {ω | σ ω < T ω}.indicator (fun ω => Real.exp (-(q * (finT σ ω : ℝ))))
    with hgdef
  have hfm : Measurable (fun ω => Real.exp (-(q * (finT σ ω : ℝ)))) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_coe_nnreal_real.comp hσf)).neg
  have hgm : Measurable g := hfm.indicator hBm
  have hgb : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1 := by
    intro ω
    simp only [hgdef, indicator_apply]
    split_ifs
    · refine ⟨(Real.exp_pos _).le, ?_⟩
      rw [Real.exp_le_one_iff]; have := mul_nonneg hq.le (finT σ ω).coe_nonneg; linarith
    · exact ⟨le_rfl, zero_le_one⟩
  have hgi : Integrable g P := Integrable.mono' (integrable_const (1 : ℝ)) hgm.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hgb ω).1]; exact (hgb ω).2)
  have hae : (fun ω => if Exit.Tplus y X b ω < T ω
      then Exit.discount q (Exit.Tplus y X b ω) else 0) =ᵐ[P] g := by
    filter_upwards [Tplus_ae 𝓕 P X hX hyb] with ω hω
    rw [hω]
    by_cases h : σ ω < T ω
    · rw [if_pos h, hgdef, indicator_of_mem (show ω ∈ {ω | σ ω < T ω} from h)]
      obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
      rw [finT_eq _ ω d hd.symm, show Sup' X (b - y) ω = (d : WithTop ℝ≥0) from hd.symm]
      change Real.exp (-q * (d : ℝ)) = _
      congr 1; ring
    · rw [if_neg h, hgdef, indicator_of_notMem (show ω ∉ {ω | σ ω < T ω} from h)]
  refine ⟨hgi.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, hgdef, integral_indicator hBm,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le)
      hfm.aestronglyMeasurable]
  exact U_val 𝓕 P X hX hq hy hyb

lemma ofReal_wexp_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q v y : ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    ENNReal.ofReal (wexp X q v y (τ ω) ω) =
      if τ ω ≠ ⊤ then Gx q v y (finT τ ω, X (finT τ ω) ω) else 0 := by
  by_cases h : τ ω = ⊤
  · rw [if_neg (not_not.2 h), h]; simp [wexp]
  · rw [if_pos h]
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
    rw [finT_eq τ ω t ht.symm, ← ht]
    rfl

lemma one_sided_toReal {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v x : ℝ} (hq : 0 < q) (hv0 : 0 ≤ v) (hvk : v < kap P X q) (hx : 0 < x) :
    (∫⁻ ω, ENNReal.ofReal (wexp X q v x (Exit.Tminus x X 0 ω) ω) ∂P).toReal =
      ZZ P X q v x - (q - Shared.psi P X v) / (kap P X q - v) * WW P X q x := by
  rw [← (S_one_sided_pf 𝓕 P X hX hq hv0 hvk hx).2,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (wexp_bound hX.isSNLevy hq.le hv0 ω).1)
      (measurable_wexp 𝓕 hX.isSNLevy _ (S_Tminus_isStoppingTime 𝓕 P X hX x 0) q v x).aestronglyMeasurable]

theorem down_real {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v y b : ℝ} (hq : 0 < q) (hv0 : 0 ≤ v) (hvk : v < kap P X q) (hy : 0 < y) (hyb : y < b) :
    Integrable (fun ω => if Exit.Tminus y X 0 ω < Exit.Tplus y X b ω
      then wexp X q v y (Exit.Tminus y X 0 ω) ω else 0) P ∧
    ∫ ω, (if Exit.Tminus y X 0 ω < Exit.Tplus y X b ω
      then wexp X q v y (Exit.Tminus y X 0 ω) ω else 0) ∂P =
      ZZ P X q v y - WW P X q y * ZZ P X q v b / WW P X q b := by
  have hXL := hX.isSNLevy
  have hb : 0 < b := hy.trans hyb
  have hc : 0 ≤ b - y := by linarith
  set σ := Sup' X (b - y) with hσdef
  set T := Exit.Tminus y X 0 with hTdef
  have hσ : IsStoppingTime 𝓕 σ := Sup'_isStoppingTime 𝓕 P X hX (b - y)
  have hT : IsStoppingTime 𝓕 T := S_Tminus_isStoppingTime 𝓕 P X hX y 0
  have hB1 : MeasurableSet {ω | T ω < σ ω} := mset_of_tau hT (lt_mem_left hT hσ)
  have hB2 : MeasurableSet {ω | σ ω < T ω} := mset_of_tau hσ (lt_mem_left hσ hT)
  have hTm : MeasurableSet {ω | T ω ≠ ⊤} := mset_of_tau hT (mset_ne_top hT)
  have hwm := measurable_wexp 𝓕 hXL _ hT q v y
  have hwb : ∀ ω, 0 ≤ wexp X q v y (T ω) ω ∧ wexp X q v y (T ω) ω ≤ Real.exp (v * 0) :=
    fun ω => wexp_bound hXL hq.le hv0 ω
  set f1 : Ω → ℝ := fun ω => if T ω < σ ω then wexp X q v y (T ω) ω else 0 with hf1
  set f2 : Ω → ℝ := fun ω => if σ ω < T ω then wexp X q v y (T ω) ω else 0 with hf2
  have hf1m : Measurable f1 := Measurable.ite hB1 hwm measurable_const
  have hf2m : Measurable f2 := Measurable.ite hB2 hwm measurable_const
  have hfb : ∀ (p : Prop) [Decidable p] (ω : Ω), 0 ≤ (if p then wexp X q v y (T ω) ω else 0) ∧
      (if p then wexp X q v y (T ω) ω else 0) ≤ Real.exp (v * 0) := by
    intro p _ ω
    split_ifs
    · exact hwb ω
    · exact ⟨le_rfl, (Real.exp_pos _).le⟩
  have hint : ∀ f : Ω → ℝ, Measurable f → (∀ ω, 0 ≤ f ω ∧ f ω ≤ Real.exp (v * 0)) →
      Integrable f P := fun f hf hb' =>
    Integrable.mono' (integrable_const (Real.exp (v * 0))) hf.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hb' ω).1]; exact (hb' ω).2)
  have hf1i := hint f1 hf1m (fun ω => hfb _ ω)
  have hf2i := hint f2 hf2m (fun ω => hfb _ ω)
  have hwi := hint _ hwm hwb
  have hsum : ∀ ω, wexp X q v y (T ω) ω = f1 ω + f2 ω := by
    intro ω
    simp only [hf1, hf2]
    rcases lt_trichotomy (T ω) (σ ω) with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · rw [if_neg (lt_irrefl _ ∘ (h ▸ ·)), if_neg (lt_irrefl _ ∘ (h ▸ ·)), add_zero]
      by_cases hT' : T ω = ⊤
      · rw [hT']; rfl
      · exfalso
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hT'
        have h1 := S_Tminus_le hXL y 0 ω t ht.symm
        have h2 := Sup'_creep hXL hc ω t (h.symm.trans ht.symm)
        linarith
    · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add]
  have hae : (fun ω => if T ω < Exit.Tplus y X b ω then wexp X q v y (T ω) ω else 0) =ᵐ[P] f1 := by
    filter_upwards [Tplus_ae 𝓕 P X hX hyb] with ω hω
    rw [hω]
  refine ⟨hf1i.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  have hI1 : ∫ ω, f1 ω ∂P = ∫ ω, wexp X q v y (T ω) ω ∂P - ∫ ω, f2 ω ∂P := by
    rw [eq_sub_iff_add_eq, ← integral_add hf1i hf2i]
    exact integral_congr_ae (ae_of_all _ fun ω => (hsum ω).symm)

  set U := ∫⁻ ω in {ω | σ ω < T ω}, ENNReal.ofReal (Real.exp (-(q * (finT σ ω : ℝ)))) ∂P
    with hUdef
  set V := ∫⁻ ω in {ω | T ω ≠ ⊤} ∩ {ω | σ ω < T ω}, Gx q v y (finT T ω, X (finT T ω) ω) ∂P
    with hVdef
  have hVl : ∫⁻ ω, ENNReal.ofReal (f2 ω) ∂P = V := by
    have : ∀ ω, ENNReal.ofReal (f2 ω) = if σ ω < T ω then
        (if T ω ≠ ⊤ then Gx q v y (finT T ω, X (finT T ω) ω) else 0) else 0 := by
      intro ω
      simp only [hf2]
      by_cases h1 : σ ω < T ω
      · rw [if_pos h1, if_pos h1]; exact ofReal_wexp_eq X q v y T ω
      · rw [if_neg h1, if_neg h1, ENNReal.ofReal_zero]
    rw [lintegral_congr this, lint_ite (fun ω => σ ω < T ω) hB2,
      lint_ite (P := P.restrict {ω | σ ω < T ω}) (fun ω => T ω ≠ ⊤) hTm,
      Measure.restrict_restrict hTm]
  have hlb : ∀ f : Ω → ℝ, (∀ ω, f ω ≤ Real.exp (v * 0)) → ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤ := by
    intro f hf
    refine ne_top_of_le_ne_top (b := ∫⁻ _ω, ENNReal.ofReal (Real.exp (v * 0)) ∂P) ?_
      (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hf ω))
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top
  have hV2 : ∫ ω, f2 ω ∂P = V.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (hfb _ ω).1)
      hf2m.aestronglyMeasurable, hVl]
  have hVt : V ≠ ⊤ := by rw [← hVl]; exact hlb f2 (fun ω => (hfb _ ω).2)
  have hU : U ≠ ⊤ := setLint_le_one _ _ fun ω => exp_fin_le_one hq.le _
  set Eb := ∫⁻ ω, ENNReal.ofReal (wexp X q v b (Exit.Tminus b X 0 ω) ω) ∂P with hEbdef
  have hEb : Eb ≠ ⊤ := hlb _ (fun ω => (wexp_bound hXL hq.le hv0 ω).2)
  have dn : ENNReal.ofReal (Real.exp (v * b)) * U * Kc P X q v =
      U * Lkw P X q b (expv v) + V * Kc P X q v := down_enn 𝓕 P X hX hy hyb
  have os : ENNReal.ofReal (Real.exp (v * b)) * Kc P X q v =
      Eb * Kc P X q v + Lkw P X q b (expv v) := one_sided_enn 𝓕 P X hX hb
  have hψ : Shared.psi P X v < q := (psi_lt_iff 𝓕 P X hX hq hv0).2 hvk
  rw [Kc_eq 𝓕 P X hX hq hv0 hvk] at dn os
  have hL : Lkw P X q b (expv v) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (os ▸ le_add_self)
  have dn' := congrArg ENNReal.toReal dn
  have os' := congrArg ENNReal.toReal os
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hU hL) (ENNReal.mul_ne_top hVt ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith))]
    at dn'
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hEb ENNReal.ofReal_ne_top) hL,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith))]
    at os'
  have hcne : (q - Shared.psi P X v)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  have hVu : V.toReal = U.toReal * Eb.toReal := by
    apply mul_right_cancel₀ hcne
    linear_combination (-1 : ℝ) * dn' + U.toReal * os'
  have hu : U.toReal = WW P X q y / WW P X q b := U_val 𝓕 P X hX hq hy hyb
  have heb : Eb.toReal = ZZ P X q v b - (q - Shared.psi P X v) / (kap P X q - v) * WW P X q b :=
    one_sided_toReal 𝓕 P X hX hq hv0 hvk hb
  have hey : ∫ ω, wexp X q v y (T ω) ω ∂P =
      ZZ P X q v y - (q - Shared.psi P X v) / (kap P X q - v) * WW P X q y :=
    (S_one_sided_pf 𝓕 P X hX hq hv0 hvk hy).2
  have hWb : WW P X q b ≠ 0 := by
    rw [WW_pos_eq 𝓕 P X hX hq hb]
    have := kap_pos 𝓕 P X hX hq
    have := Gq_toReal_pos 𝓕 P X hX hq hb
    positivity
  rw [hI1, hV2, hey, hVu, hu, heb]
  field_simp
  ring

lemma Tminus_shift {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (x a : ℝ) (ω : Ω) :
    Exit.Tminus x X a ω = Exit.Tminus (x - a) X 0 ω := by
  have : {t : ℝ≥0 | 0 < t ∧ x + X t ω ≤ a} = {t : ℝ≥0 | 0 < t ∧ x - a + X t ω ≤ 0} := by
    ext t; simp only [mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  unfold Exit.Tminus; rw [this]

lemma Tplus_shift {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (x a b : ℝ) (ω : Ω) :
    Exit.Tplus x X b ω = Exit.Tplus (x - a) X (b - a) ω := by
  have : {t : ℝ≥0 | 0 < t ∧ b ≤ x + X t ω} = {t : ℝ≥0 | 0 < t ∧ b - a ≤ x - a + X t ω} := by
    ext t; simp only [mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  unfold Exit.Tplus; rw [this]

lemma wexp_shift {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q v x a : ℝ) (T : WithTop ℝ≥0) (ω : Ω) :
    wexp X q v x T ω = Real.exp (v * a) * wexp X q v (x - a) T ω := by
  induction T using WithTop.recTopCoe with
  | top => change (0 : ℝ) = Real.exp (v * a) * 0; rw [mul_zero]
  | coe t =>
    change Real.exp (-q * (t : ℝ) + v * (x + X t ω)) =
      Real.exp (v * a) * Real.exp (-q * (t : ℝ) + v * (x - a + X t ω))
    rw [← Real.exp_add]; congr 1; ring

theorem S_two_sided_up_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q a b x : ℝ} (hq : 0 < q) (hax : a < x) (hxb : x < b) :
    Integrable (fun ω => if Exit.Tplus x X b ω < Exit.Tminus x X a ω
      then Exit.discount q (Exit.Tplus x X b ω) else 0) P ∧
    ∫ ω, (if Exit.Tplus x X b ω < Exit.Tminus x X a ω
      then Exit.discount q (Exit.Tplus x X b ω) else 0) ∂P = WW P X q (x - a) / WW P X q (b - a) := by
  have heq : (fun ω => if Exit.Tplus x X b ω < Exit.Tminus x X a ω
      then Exit.discount q (Exit.Tplus x X b ω) else 0) =
      (fun ω => if Exit.Tplus (x - a) X (b - a) ω < Exit.Tminus (x - a) X 0 ω
      then Exit.discount q (Exit.Tplus (x - a) X (b - a) ω) else 0) := by
    funext ω; rw [Tplus_shift X x a b ω, Tminus_shift X x a ω]
  rw [heq]
  exact up_real 𝓕 P X hX hq (by linarith) (by linarith)

theorem S_two_sided_down_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v a b x : ℝ} (hq : 0 < q) (hv0 : 0 ≤ v) (hvk : v < kap P X q) (hax : a < x) (hxb : x < b) :
    Integrable (fun ω => if Exit.Tminus x X a ω < Exit.Tplus x X b ω
      then wexp X q v x (Exit.Tminus x X a ω) ω else 0) P ∧
    ∫ ω, (if Exit.Tminus x X a ω < Exit.Tplus x X b ω
      then wexp X q v x (Exit.Tminus x X a ω) ω else 0) ∂P =
      Real.exp (v * a) * (ZZ P X q v (x - a) -
        WW P X q (x - a) * ZZ P X q v (b - a) / WW P X q (b - a)) := by
  have heq : (fun ω => if Exit.Tminus x X a ω < Exit.Tplus x X b ω
      then wexp X q v x (Exit.Tminus x X a ω) ω else 0) =
      (fun ω => Real.exp (v * a) * (if Exit.Tminus (x - a) X 0 ω < Exit.Tplus (x - a) X (b - a) ω
      then wexp X q v (x - a) (Exit.Tminus (x - a) X 0 ω) ω else 0)) := by
    funext ω
    rw [Tplus_shift X x a b ω, Tminus_shift X x a ω]
    split_ifs
    · exact wexp_shift X q v x a _ ω
    · rw [mul_zero]
  have h := down_real 𝓕 P X hX hq hv0 hvk (y := x - a) (b := b - a) (by linarith) (by linarith)
  rw [heq]
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2]⟩


end Avram2004.EX.EXIT

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v a b x : ℝ} (hq : 0 < q) (hv0 : 0 ≤ v) (hvk : v < kap P X q) (hax : a < x) (hxb : x < b) :
    Integrable (fun ω => if Exit.Tminus x X a ω < Exit.Tplus x X b ω
      then wexp X q v x (Exit.Tminus x X a ω) ω else 0) P ∧
    ∫ ω, (if Exit.Tminus x X a ω < Exit.Tplus x X b ω
      then wexp X q v x (Exit.Tminus x X a ω) ω else 0) ∂P =
      Real.exp (v * a) * (ZZ P X q v (x - a) -
        WW P X q (x - a) * ZZ P X q v (b - a) / WW P X q (b - a)) :=
  @Avram2004.EX.EXIT.S_two_sided_down_pf Ω m 𝓕 P _ X hX q v a b x hq hv0 hvk hax hxb
