-- Prove2me | solution 1 for ReflectedRWLDP.SamplePath.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:33:17.424376+00:00
-- url     : https://prove2.me/submissions/4e4a26f9-38a8-4b36-8bcf-522ec54961c9

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal


section Sec_ParamCore

open Set Filter Topology

namespace ReflectedRWLDP.SamplePath

/-- Hypotheses on a "clock" `G` (with left limits `Gm`) for building a parametrization. -/
structure GoodClock {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) : Prop where
  Gm0 : Gm 0 = 0
  G0 : 0 ≤ G 0
  grow : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, s ≤ t → G s + (t - s) ≤ G t
  rc : ∀ t ∈ Ico (0:ℝ) T, ContinuousWithinAt G (Ici t) t
  Gm_ge : ∀ t ∈ Ioc (0:ℝ) T, ∀ s ∈ Ico (0:ℝ) t, G s ≤ Gm t
  Gm_approx : ∀ t ∈ Ioc (0:ℝ) T, ∀ ε > 0, ∃ s ∈ Ico (0:ℝ) t, Gm t - ε < G s
  jump_iff : ∀ t ∈ Icc (0:ℝ) T, Gm t < G t ↔ jump ξ t ≠ 0

namespace GoodClock

variable {T : ℝ} {ξ : DPath T} {G Gm : ℝ → ℝ}

/-- The time coordinate of the clock parametrization. -/
noncomputable def tau (T : ℝ) (G : ℝ → ℝ) (σ : ℝ) : ℝ := sInf {t ∈ Icc (0:ℝ) T | σ ≤ G t}

/-- The fraction of the jump at time `tau σ` reached at clock value `σ`. -/
noncomputable def frac (T : ℝ) (G Gm : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (σ - Gm (tau T G σ)) / (G (tau T G σ) - Gm (tau T G σ))

/-- The space coordinate of the clock parametrization. -/
noncomputable def uP {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) (σ : ℝ) : ℝ :=
  leftLim0 ξ (tau T G σ) + frac T G Gm σ * jump ξ (tau T G σ)

lemma Gm_le_G (h : GoodClock ξ G Gm) (hT : 0 ≤ T) : ∀ t ∈ Icc (0:ℝ) T, Gm t ≤ G t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0; rw [h.Gm0]; exact h.G0
  · by_contra hlt
    push Not at hlt
    obtain ⟨s, hs, hs2⟩ := h.Gm_approx t ⟨hpos, ht.2⟩ (Gm t - G t) (by linarith)
    have := h.grow s ⟨hs.1, by linarith [hs.2, ht.2]⟩ t ht hs.2.le
    linarith [hs.2]

lemma G_mono (h : GoodClock ξ G Gm) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hst : s ≤ t) : G s ≤ G t := by
  have := h.grow s hs t ht hst; linarith

lemma G_strictMono (h : GoodClock ξ G Gm) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T)
    (ht : t ∈ Icc (0:ℝ) T) (hst : s < t) : G s < G t := by
  have := h.grow s hs t ht hst.le; linarith

section tau

variable (h : GoodClock ξ G Gm) (hT : 0 ≤ T)
include h hT

lemma tau_set_nonempty {σ : ℝ} (hσ : σ ≤ G T) : {t ∈ Icc (0:ℝ) T | σ ≤ G t}.Nonempty :=
  ⟨T, ⟨⟨hT, le_rfl⟩, hσ⟩⟩

lemma tau_mem {σ : ℝ} (hσ : σ ≤ G T) : tau T G σ ∈ Icc (0:ℝ) T := by
  have hne := tau_set_nonempty h hT hσ
  have hbdd : BddBelow {t ∈ Icc (0:ℝ) T | σ ≤ G t} := ⟨0, fun x hx => hx.1.1⟩
  constructor
  · exact le_csInf hne (fun x hx => hx.1.1)
  · exact csInf_le hbdd ⟨⟨hT, le_rfl⟩, hσ⟩

lemma tau_le {σ t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hσt : σ ≤ G t) : tau T G σ ≤ t :=
  csInf_le ⟨0, fun x hx => hx.1.1⟩ ⟨ht, hσt⟩

lemma G_lt_of_lt_tau {σ s : ℝ} (hσ : σ ≤ G T) (hs : s ∈ Icc (0:ℝ) T) (hlt : s < tau T G σ) :
    G s < σ := by
  by_contra hc
  push Not at hc
  have := tau_le h hT hs hc
  linarith

lemma le_G_tau {σ : ℝ} (hσ : σ ≤ G T) : σ ≤ G (tau T G σ) := by
  have hmem := tau_mem h hT hσ
  rcases eq_or_lt_of_le hmem.2 with heq | hlt
  · rw [heq]; exact hσ
  · -- right-continuity of `G` at `tau σ`
    by_contra hc
    push Not at hc
    have hrc := h.rc _ ⟨hmem.1, hlt⟩
    have hev : ∀ᶠ t in 𝓝[Ici (tau T G σ)] (tau T G σ), G t < σ :=
      hrc.eventually (gt_mem_nhds hc)
    rw [Filter.Eventually, mem_nhdsWithin] at hev
    obtain ⟨U, hU, hxU, hUs⟩ := hev
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hxU
    set t0 := tau T G σ
    set t1 := min (t0 + ε / 2) T
    have ht1 : t0 < t1 := lt_min (by linarith) hlt
    have ht1mem : t1 ∈ Icc (0:ℝ) T := ⟨by linarith [hmem.1], min_le_right _ _⟩
    -- every `t ∈ (t0, t1]` has `G t < σ`
    have hGt1 : G t1 < σ := by
      apply hUs
      refine ⟨hball ?_, ht1.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> [linarith; linarith [min_le_left (t0 + ε / 2) T]]
    -- but the infimum is approximated from above
    obtain ⟨t, ⟨htmem, hσt⟩, htlt⟩ := (csInf_lt_iff ⟨0, fun x hx => hx.1.1⟩
      (tau_set_nonempty h hT hσ)).mp (show t0 < t1 from ht1)
    have := G_mono h htmem ht1mem htlt.le
    linarith

lemma Gm_tau_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) : Gm (tau T G σ) ≤ σ := by
  have hmem := tau_mem h hT hσ
  rcases eq_or_lt_of_le hmem.1 with h0 | hpos
  · rw [← h0, h.Gm0]; exact hσ0
  · by_contra hc
    push Not at hc
    obtain ⟨s, hs, hs2⟩ := h.Gm_approx _ ⟨hpos, hmem.2⟩ (Gm (tau T G σ) - σ) (by linarith)
    have := G_lt_of_lt_tau h hT hσ ⟨hs.1, by linarith [hs.2, hmem.2]⟩ hs.2
    linarith

lemma tau_mono {σ σ' : ℝ} (hσ' : σ' ≤ G T) (hle : σ ≤ σ') : tau T G σ ≤ tau T G σ' :=
  by
  have hmem := tau_mem h hT hσ'
  exact tau_le h hT hmem (le_trans hle (le_G_tau h hT hσ'))

lemma tau_lip {σ σ' : ℝ} (hσ' : σ' ≤ G T) (hle : σ ≤ σ') :
    tau T G σ' ≤ tau T G σ + (σ' - σ) := by
  have hσ : σ ≤ G T := le_trans hle hσ'
  have hmem := tau_mem h hT hσ
  set t' := tau T G σ + (σ' - σ)
  by_cases ht' : T ≤ t'
  · exact le_trans (tau_mem h hT hσ').2 ht'
  · push Not at ht'
    have ht'mem : t' ∈ Icc (0:ℝ) T := ⟨by linarith [hmem.1], ht'.le⟩
    apply tau_le h hT ht'mem
    have := h.grow _ hmem t' ht'mem (by linarith)
    have := le_G_tau h hT hσ
    linarith

lemma frac_mem {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) : frac T G Gm σ ∈ Icc (0:ℝ) 1 := by
  unfold frac
  have h1 := Gm_tau_le h hT hσ0 hσ
  have h2 := le_G_tau h hT hσ
  rcases eq_or_lt_of_le (Gm_le_G h hT _ (tau_mem h hT hσ)) with heq | hlt
  · rw [heq, sub_self, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by linarith)]; linarith


end tau

/-- `uP σ` in terms of the clock value: `uP σ = L + (σ - Gm) * c` where `c = jump/(G - Gm)`. -/
lemma uP_eq (σ : ℝ) :
    uP ξ G Gm σ = leftLim0 ξ (tau T G σ) +
      (σ - Gm (tau T G σ)) * (jump ξ (tau T G σ) / (G (tau T G σ) - Gm (tau T G σ))) := by
  unfold uP frac; ring

/-- At the top of the flat piece the space coordinate is `ξ(tau σ)`. -/
lemma xi_eq (hT : 0 ≤ T) (h : GoodClock ξ G Gm) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ξ t = leftLim0 ξ t + (G t - Gm t) * (jump ξ t / (G t - Gm t)) := by
  rcases eq_or_lt_of_le (Gm_le_G h hT t ht) with heq | hlt
  · have hj : jump ξ t = 0 := by
      by_contra hj; exact absurd heq (ne_of_lt ((h.jump_iff t ht).mpr hj))
    rw [heq, sub_self, zero_mul, add_zero]
    have : ξ t = leftLim0 ξ t + jump ξ t := by unfold jump; ring
    rw [this, hj, add_zero]
  · rw [mul_div_cancel₀ _ (by linarith : G t - Gm t ≠ 0)]
    unfold jump; ring

lemma abs_convex_le {a b c e θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (ha : |a - c| ≤ e) (hb : |b - c| ≤ e) :
    |a + θ * (b - a) - c| ≤ e := by
  have : a + θ * (b - a) - c = (1 - θ) * (a - c) + θ * (b - c) := by ring
  rw [this]
  calc |(1 - θ) * (a - c) + θ * (b - c)| ≤ |(1 - θ) * (a - c)| + |θ * (b - c)| := abs_add_le _ _
    _ = (1 - θ) * |a - c| + θ * |b - c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * e + θ * e := by
        gcongr
        · linarith [hθ.2]
        · exact hθ.1
    _ = e := by ring

/-- Right side control of a càdlàg path. -/
lemma right_ctrl (ξ : DPath T) {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ioc t0 T, s < t0 + δ →
      |leftLim0 ξ s - ξ t0| ≤ ε ∧ |ξ s - ξ t0| ≤ ε := by
  rcases eq_or_lt_of_le ht0.2 with heq | hlt
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exfalso; rw [heq] at hs; exact absurd hs.2 (not_le.mpr hs.1)
  · have hrc := ξ.2.1 t0 ⟨ht0.1, hlt⟩
    rw [Metric.continuousWithinAt_iff] at hrc
    obtain ⟨δ, hδ, hδ'⟩ := hrc ε hε
    have key : ∀ r, t0 ≤ r → r < t0 + δ → |ξ r - ξ t0| < ε := by
      intro r hr1 hr2
      have := hδ' (x := r) hr1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨δ, hδ, fun s hs hsδ => ⟨?_, (key s hs.1.le hsδ).le⟩⟩
    have hs0 : s ≠ 0 := by linarith [hs.1, ht0.1]
    have hspos : 0 < s := by linarith [hs.1, ht0.1]
    unfold leftLim0; rw [if_neg hs0]
    obtain ⟨l, hl⟩ := ξ.2.2.1 s ⟨hspos, hs.2⟩
    rw [leftLim_eq_of_tendsto hl]
    have hev : ∀ᶠ r in 𝓝[<] s, ξ r ∈ Icc (ξ t0 - ε) (ξ t0 + ε) := by
      have : Ioo t0 s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hs.1
      filter_upwards [this] with r hr
      have := key r hr.1.le (by linarith [hr.2])
      rw [abs_lt] at this
      exact ⟨by linarith, by linarith⟩
    have hmem := isClosed_Icc.mem_of_tendsto hl hev
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]

/-- Left side control of a càdlàg path. -/
lemma left_ctrl (ξ : DPath T) {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ico 0 t0, t0 - δ < s →
      |leftLim0 ξ s - leftLim0 ξ t0| ≤ ε ∧ |ξ s - leftLim0 ξ t0| ≤ ε := by
  rcases eq_or_lt_of_le ht0.1 with heq | hpos
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exfalso; rw [← heq] at hs; exact absurd hs.2 (not_lt.mpr hs.1)
  · obtain ⟨l, hl⟩ := ξ.2.2.1 t0 ⟨hpos, ht0.2⟩
    have hL : leftLim0 ξ t0 = l := by
      unfold leftLim0; rw [if_neg (ne_of_gt hpos)]; exact leftLim_eq_of_tendsto hl
    rw [hL]
    rw [Metric.tendsto_nhdsWithin_nhds] at hl
    obtain ⟨δ, hδ, hδ'⟩ := hl ε hε
    have key : ∀ r, t0 - δ < r → r < t0 → |ξ r - l| < ε := by
      intro r hr1 hr2
      have := hδ' (x := r) hr2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨min δ t0, lt_min hδ hpos, fun s hs hsδ => ⟨?_, (key s (by linarith [min_le_left δ t0]) hs.2).le⟩⟩
    have hspos : 0 < s := by linarith [min_le_right δ t0]
    unfold leftLim0; rw [if_neg (ne_of_gt hspos)]
    obtain ⟨m, hm⟩ := ξ.2.2.1 s ⟨hspos, by linarith [hs.2, ht0.2]⟩
    rw [leftLim_eq_of_tendsto hm]
    have hev : ∀ᶠ r in 𝓝[<] s, ξ r ∈ Icc (l - ε) (l + ε) := by
      have : Ioo (t0 - min δ t0) s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hsδ
      filter_upwards [this] with r hr
      have := key r (by linarith [hr.1, min_le_left δ t0]) (by linarith [hr.2, hs.2])
      rw [abs_lt] at this
      exact ⟨by linarith, by linarith⟩
    have hmem := isClosed_Icc.mem_of_tendsto hm hev
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]

section cont

variable (h : GoodClock ξ G Gm) (hT : 0 ≤ T)
include h hT

lemma uP_mem_seg {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) {c e : ℝ}
    (ha : |leftLim0 ξ (tau T G σ) - c| ≤ e) (hb : |ξ (tau T G σ) - c| ≤ e) :
    |uP ξ G Gm σ - c| ≤ e := by
  unfold uP jump
  exact abs_convex_le (frac_mem h hT hσ0 hσ) ha hb

lemma continuousOn_uP : ContinuousOn (uP ξ G Gm) (Icc 0 (G T)) := by
  intro σ0 hσ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set t0 := tau T G σ0 with ht0def
  have ht0 : t0 ∈ Icc 0 T := tau_mem h hT hσ0.2
  set c := jump ξ t0 / (G t0 - Gm t0)
  obtain ⟨δr, hδr, hR⟩ := right_ctrl ξ ht0 (by positivity : (0:ℝ) < ε / 4)
  obtain ⟨δl, hδl, hL⟩ := left_ctrl ξ ht0 (by positivity : (0:ℝ) < ε / 4)
  refine ⟨min (min δr δl) (ε / 2 / (|c| + 1)), lt_min (lt_min hδr hδl)
    (div_pos (half_pos hε) (by positivity)), ?_⟩
  intro σ hσ hdist
  rw [Real.dist_eq] at hdist ⊢
  have hd1 : |σ - σ0| < δr := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd2 : |σ - σ0| < δl := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
  have hd3 : |σ - σ0| * |c| ≤ ε / 2 := by
    have h3 : |σ - σ0| < ε / 2 / (|c| + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [abs_nonneg (σ - σ0), abs_nonneg c]
  have hu0 : uP ξ G Gm σ0 = leftLim0 ξ t0 + (σ0 - Gm t0) * c := uP_eq σ0
  have hξ0 : ξ t0 = leftLim0 ξ t0 + (G t0 - Gm t0) * c := xi_eq hT h ht0
  set t := tau T G σ with htdef
  have ht : t ∈ Icc 0 T := tau_mem h hT hσ.2
  rcases lt_trichotomy t t0 with hlt | heq | hgt
  · -- left case
    have hσσ0 : σ ≤ σ0 := by
      by_contra hc; push Not at hc
      have : t0 ≤ t := tau_mono h hT hσ.2 hc.le
      linarith
    have ht0pos : 0 < t0 := lt_of_le_of_lt ht.1 hlt
    have hσGm : σ ≤ Gm t0 := le_trans (le_G_tau h hT hσ.2) (h.Gm_ge t0 ⟨ht0pos, ht0.2⟩ t ⟨ht.1, hlt⟩)
    have hGmσ0 : Gm t0 ≤ σ0 := Gm_tau_le h hT hσ0.1 hσ0.2
    have hlip : t0 ≤ t + (σ0 - σ) := tau_lip h hT hσ0.2 hσσ0
    have habs : |σ - σ0| = σ0 - σ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    obtain ⟨hA, hB⟩ := hL t ⟨ht.1, hlt⟩ (by linarith)
    have hmain := uP_mem_seg h hT hσ.1 hσ.2 hA hB
    have hx : |uP ξ G Gm σ0 - leftLim0 ξ t0| ≤ ε / 2 := by
      rw [hu0, add_sub_cancel_left, abs_mul, abs_of_nonneg (by linarith)]
      calc (σ0 - Gm t0) * |c| ≤ |σ - σ0| * |c| := by
            rw [habs]; gcongr <;> linarith
        _ ≤ ε / 2 := hd3
    calc |uP ξ G Gm σ - uP ξ G Gm σ0|
        ≤ |uP ξ G Gm σ - leftLim0 ξ t0| + |uP ξ G Gm σ0 - leftLim0 ξ t0| := by
          rw [abs_sub_comm (uP ξ G Gm σ0)]; exact abs_sub_le _ _ _
      _ < ε := by linarith
  · -- same time
    have hu : uP ξ G Gm σ = leftLim0 ξ t0 + (σ - Gm t0) * c := by rw [uP_eq σ, ← htdef, heq]
    rw [hu, hu0]
    have : leftLim0 ξ t0 + (σ - Gm t0) * c - (leftLim0 ξ t0 + (σ0 - Gm t0) * c)
        = (σ - σ0) * c := by ring
    rw [this, abs_mul]; linarith
  · -- right case
    have hσσ0 : σ0 ≤ σ := by
      by_contra hc; push Not at hc
      have : t ≤ t0 := tau_mono h hT hσ0.2 hc.le
      linarith
    have hGσ : G t0 < σ := by
      by_contra hc; push Not at hc
      have : t ≤ t0 := tau_le h hT ht0 hc
      linarith
    have hσ0G : σ0 ≤ G t0 := le_G_tau h hT hσ0.2
    have hlip : t ≤ t0 + (σ - σ0) := tau_lip h hT hσ.2 hσσ0
    have habs : |σ - σ0| = σ - σ0 := abs_of_nonneg (by linarith)
    obtain ⟨hA, hB⟩ := hR t ⟨hgt, ht.2⟩ (by linarith)
    have hmain := uP_mem_seg h hT hσ.1 hσ.2 hA hB
    have hx : |uP ξ G Gm σ0 - ξ t0| ≤ ε / 2 := by
      rw [hu0, hξ0]
      have : leftLim0 ξ t0 + (σ0 - Gm t0) * c - (leftLim0 ξ t0 + (G t0 - Gm t0) * c)
          = -((G t0 - σ0) * c) := by ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
      calc (G t0 - σ0) * |c| ≤ |σ - σ0| * |c| := by
            rw [habs]; gcongr <;> linarith
        _ ≤ ε / 2 := hd3
    calc |uP ξ G Gm σ - uP ξ G Gm σ0|
        ≤ |uP ξ G Gm σ - ξ t0| + |uP ξ G Gm σ0 - ξ t0| := by
          rw [abs_sub_comm (uP ξ G Gm σ0)]; exact abs_sub_le _ _ _
      _ < ε := by linarith

lemma continuousOn_tau : ContinuousOn (tau T G) (Icc 0 (G T)) := by
  intro σ0 hσ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun σ hσ hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  rcases le_total σ σ0 with hle | hle
  · have h1 := tau_mono h hT hσ0.2 hle
    have h2 := tau_lip h hT hσ0.2 hle
    rw [abs_lt] ; rw [abs_lt] at hd; constructor <;> linarith
  · have h1 := tau_mono h hT hσ.2 hle
    have h2 := tau_lip h hT hσ.2 hle
    rw [abs_lt] ; rw [abs_lt] at hd; constructor <;> linarith


lemma Gm_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : 0 ≤ Gm t := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · rw [← h0, h.Gm0]
  · exact le_trans h.G0 (h.Gm_ge t ⟨hpos, ht.2⟩ 0 ⟨le_rfl, hpos⟩)

lemma G_lt_Gm {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) (hst : s < t) :
    G s < Gm t := by
  have htpos : 0 < t := lt_of_le_of_lt hs.1 hst
  have h1 := G_strictMono h hs ⟨by linarith [hs.1], by linarith [ht.2]⟩
    (show s < (s + t) / 2 by linarith)
  have h2 := h.Gm_ge t ⟨htpos, ht.2⟩ ((s + t) / 2) ⟨by linarith [hs.1], by linarith⟩
  linarith

lemma mem_extGraph {σ : ℝ} (hσ : σ ∈ Icc 0 (G T)) :
    (uP ξ G Gm σ, tau T G σ) ∈ extGraph ξ := by
  refine ⟨tau_mem h hT hσ.2, ?_⟩
  show uP ξ G Gm σ ∈ _
  have hθ := frac_mem h hT hσ.1 hσ.2
  unfold uP jump
  set a := leftLim0 ξ (tau T G σ)
  set b := ξ (tau T G σ)
  set θ := frac T G Gm σ
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    constructor <;> nlinarith [hθ.1, hθ.2]
  · rw [min_eq_right hab, max_eq_left hab]
    constructor <;> nlinarith [hθ.1, hθ.2]

lemma surj_extGraph {q : ℝ × ℝ} (hq : q ∈ extGraph ξ) :
    ∃ σ ∈ Icc 0 (G T), (uP ξ G Gm σ, tau T G σ) = q := by
  obtain ⟨u, t⟩ := q
  obtain ⟨ht, hu⟩ := hq
  simp only at ht hu
  set L := leftLim0 ξ t
  set θ := (u - L) / jump ξ t
  have hGmG := Gm_le_G h hT t ht
  have hjb : jump ξ t = ξ t - L := rfl
  have hθ : θ ∈ Icc (0:ℝ) 1 := by
    rcases eq_or_ne (jump ξ t) 0 with hj | hj
    · simp only [θ, hj, div_zero]; exact ⟨le_rfl, zero_le_one⟩
    · rcases lt_or_gt_of_ne hj with hneg | hpos
      · have hlt : ξ t < L := by linarith
        rw [min_eq_right hlt.le, max_eq_left hlt.le] at hu
        constructor
        · exact div_nonneg_of_nonpos (by linarith [hu.2]) hneg.le
        · rw [div_le_one_of_neg hneg]; linarith [hu.1]
      · have hlt : L < ξ t := by linarith
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hu
        constructor
        · exact div_nonneg (by linarith [hu.1]) hpos.le
        · rw [div_le_one hpos]; linarith [hu.2]
  set σ := Gm t + (G t - Gm t) * θ with hσdef
  have hσ1 : Gm t ≤ σ := by nlinarith [hθ.1]
  have hσ2 : σ ≤ G t := by nlinarith [hθ.2]
  have hσmem : σ ∈ Icc 0 (G T) :=
    ⟨le_trans (Gm_nonneg h hT ht) hσ1, le_trans hσ2 (G_mono h ht ⟨hT, le_rfl⟩ ht.2)⟩
  have htau : tau T G σ = t := by
    apply le_antisymm (tau_le h hT ht hσ2)
    by_contra hc
    push Not at hc
    have hm := tau_mem h hT hσmem.2
    have h1 := G_lt_Gm h hT hm ht hc
    have h2 := le_G_tau h hT hσmem.2
    linarith
  refine ⟨σ, hσmem, ?_⟩
  have hu' : uP ξ G Gm σ = u := by
    unfold uP frac
    rw [htau]
    rcases eq_or_lt_of_le hGmG with heq | hlt
    · have hj : jump ξ t = 0 := by
        by_contra hj; exact absurd heq (ne_of_lt ((h.jump_iff t ht).mpr hj))
      have hξL : ξ t = L := by linarith
      rw [hξL, min_self, max_self] at hu
      rw [hj, mul_zero, add_zero]; exact le_antisymm hu.1 hu.2
    · have hj : jump ξ t ≠ 0 := (h.jump_iff t ht).mp hlt
      have : (σ - Gm t) / (G t - Gm t) = θ := by
        rw [hσdef]; field_simp; ring
      rw [this]
      simp only [θ]
      field_simp
      ring
  rw [hu', htau]

lemma strict {σ σ' : ℝ} (hσ : σ ∈ Icc 0 (G T)) (hσ' : σ' ∈ Icc 0 (G T)) (hlt : σ < σ') :
    graphLT ξ (uP ξ G Gm σ, tau T G σ) (uP ξ G Gm σ', tau T G σ') := by
  have hmono := tau_mono h hT hσ'.2 hlt.le
  rcases eq_or_lt_of_le hmono with heq | hlt'
  · right
    refine ⟨heq, ?_⟩
    simp only
    set t := tau T G σ
    have ht : t ∈ Icc 0 T := tau_mem h hT hσ.2
    have hGmσ : Gm t ≤ σ := Gm_tau_le h hT hσ.1 hσ.2
    have hσ'G : σ' ≤ G t := by rw [heq]; exact le_G_tau h hT hσ'.2
    have hGG : Gm t < G t := by linarith
    have hj : jump ξ t ≠ 0 := (h.jump_iff t ht).mp hGG
    have e1 : leftLim0 ξ t - uP ξ G Gm σ = -(frac T G Gm σ * jump ξ t) := by unfold uP; ring
    have e2 : leftLim0 ξ t - uP ξ G Gm σ' = -(frac T G Gm σ' * jump ξ t) := by
      unfold uP; rw [← heq]; ring
    rw [← heq, e1, e2, abs_neg, abs_neg, abs_mul, abs_mul]
    have hf1 := frac_mem h hT hσ.1 hσ.2
    have hf2 := frac_mem h hT hσ'.1 hσ'.2
    rw [abs_of_nonneg hf1.1, abs_of_nonneg hf2.1]
    apply mul_lt_mul_of_pos_right _ (abs_pos.mpr hj)
    unfold frac
    rw [← heq]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · left; exact hlt'

end cont

/-- The rescaled clock parametrization on `[0,T]`. -/
noncomputable def Pu {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) (s : ℝ) : ℝ :=
  uP ξ G Gm (s * (G T / T))

/-- The rescaled clock parametrization on `[0,T]` (time coordinate). -/
noncomputable def Pt (T : ℝ) (G : ℝ → ℝ) (s : ℝ) : ℝ := tau T G (s * (G T / T))

lemma clock_param (h : GoodClock ξ G Gm) (hT : 0 < T) :
    IsParam ξ (Pu ξ G Gm) (Pt T G) ∧
      ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
        graphLT ξ (Pu ξ G Gm s₁, Pt T G s₁) (Pu ξ G Gm s₂, Pt T G s₂) := by
  have hGT : T ≤ G T := by
    have := h.grow 0 ⟨le_rfl, hT.le⟩ T ⟨hT.le, le_rfl⟩ hT.le
    linarith [h.G0]
  have hc : 0 < G T / T := div_pos (by linarith) hT
  have hmaps : MapsTo (fun s => s * (G T / T)) (Icc 0 T) (Icc 0 (G T)) := by
    intro s hs
    refine ⟨mul_nonneg hs.1 hc.le, ?_⟩
    calc s * (G T / T) ≤ T * (G T / T) := mul_le_mul_of_nonneg_right hs.2 hc.le
      _ = G T := by field_simp
  have hcont : Continuous (fun s : ℝ => s * (G T / T)) := continuous_id.mul continuous_const
  have hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ξ (Pu ξ G Gm s₁, Pt T G s₁) (Pu ξ G Gm s₂, Pt T G s₂) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    exact strict h hT.le (hmaps hs₁) (hmaps hs₂) (mul_lt_mul_of_pos_right hlt hc)
  refine ⟨⟨(continuousOn_uP h hT.le).comp hcont.continuousOn hmaps,
    (continuousOn_tau h hT.le).comp hcont.continuousOn hmaps, ?_, ?_⟩, hstrict⟩
  · apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact mem_extGraph h hT.le (hmaps hs)
    · intro q hq
      obtain ⟨σ, hσ, hσq⟩ := surj_extGraph h hT.le hq
      refine ⟨σ / (G T / T), ⟨div_nonneg hσ.1 hc.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hc]
        calc σ ≤ G T := hσ.2
          _ = T * (G T / T) := by field_simp
      · simp only [Pu, Pt]
        rw [div_mul_cancel₀ _ hc.ne']
        exact hσq
  · intro s₁ hs₁ s₂ hs₂ hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · left; rw [heq]
    · right; exact hstrict s₁ hs₁ s₂ hs₂ hlt

end GoodClock

end ReflectedRWLDP.SamplePath

end Sec_ParamCore

section Sec_ParamTri

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

lemma graphLT_irrefl (ξ : DPath T) (q : ℝ × ℝ) : ¬ graphLT ξ q q := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma graphLT_trans (ξ : DPath T) {a b c : ℝ × ℝ} (hab : graphLT ξ a b) (hbc : graphLT ξ b c) :
    graphLT ξ a c := by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, by rw [h1] at h1' ⊢; rw [h2] at h1' ⊢; exact h1'.trans (h2 ▸ h2')⟩

lemma graphLE_not_LT (ξ : DPath T) {a b : ℝ × ℝ} (hab : graphLE ξ a b) (hba : graphLT ξ b a) :
    False := by
  rcases hab with rfl | hab
  · exact graphLT_irrefl ξ a hba
  · exact graphLT_irrefl ξ a (graphLT_trans ξ hab hba)

/-- A continuous nondecreasing self-map of `[0,T]` fixing the endpoints. -/
structure IsReparam (T : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 T)
  mono : MonotoneOn f (Icc 0 T)
  zero : f 0 = 0
  top : f T = T

lemma IsReparam.mapsTo {f : ℝ → ℝ} (hf : IsReparam T f) (hT : 0 ≤ T) :
    MapsTo f (Icc 0 T) (Icc 0 T) := by
  intro s hs
  constructor
  · rw [← hf.zero]; exact hf.mono ⟨le_rfl, hT⟩ hs hs.1
  · rw [← hf.top]; exact hf.mono hs ⟨hT, le_rfl⟩ hs.2

lemma IsReparam.image_eq {f : ℝ → ℝ} (hf : IsReparam T f) (hT : 0 ≤ T) :
    f '' Icc 0 T = Icc 0 T := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩; exact hf.mapsTo hT hs
  · have := intermediate_value_Icc hT hf.cont
    rwa [hf.zero, hf.top] at this

/-- Precomposing a parametrization with a reparametrization gives a parametrization. -/
lemma IsParam.comp {ξ : DPath T} {u t f : ℝ → ℝ} (hp : IsParam ξ u t) (hf : IsReparam T f)
    (hT : 0 ≤ T) : IsParam ξ (u ∘ f) (t ∘ f) := by
  obtain ⟨hu, ht, him, hmono⟩ := hp
  refine ⟨hu.comp hf.cont (hf.mapsTo hT), ht.comp hf.cont (hf.mapsTo hT), ?_, ?_⟩
  · rw [← him]; conv_rhs => rw [← hf.image_eq hT]
    rw [image_image]; rfl
  · intro s₁ hs₁ s₂ hs₂ hle
    exact hmono _ (hf.mapsTo hT hs₁) _ (hf.mapsTo hT hs₂) (hf.mono hs₁ hs₂ hle)

lemma supDist_comp_le {f u v : ℝ → ℝ} (hf : MapsTo f (Icc 0 T) (Icc 0 T)) :
    supDist T (u ∘ f) (v ∘ f) ≤ supDist T u v := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  exact le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |u s - v s|) (f s) (hf hs)

lemma supDist_triangle (f g k : ℝ → ℝ) :
    supDist T f k ≤ supDist T f g + supDist T g k := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  calc ENNReal.ofReal |f s - k s| ≤ ENNReal.ofReal |f s - g s| + ENNReal.ofReal |g s - k s| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ ≤ _ := add_le_add
        (le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |f s - g s|) s hs)
        (le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |g s - k s|) s hs)

lemma supDist_congr {f f' g g' : ℝ → ℝ} (hf : ∀ s ∈ Icc (0:ℝ) T, f s = f' s)
    (hg : ∀ s ∈ Icc (0:ℝ) T, g s = g' s) : supDist T f g = supDist T f' g' := by
  unfold supDist
  refine iSup_congr fun s => iSup_congr fun hs => ?_
  rw [hf s hs, hg s hs]

lemma supDist_self (f : ℝ → ℝ) : supDist T f f = 0 := by
  unfold supDist; simp

/-- Factorization of any parametrization through a strictly increasing one. -/
lemma factor_through {ζ : DPath T} (hT : 0 < T) {Pu Pt : ℝ → ℝ} (hP : IsParam ζ Pu Pt)
    (hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ζ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂))
    {v r : ℝ → ℝ} (hp : IsParam ζ v r) :
    ∃ f : ℝ → ℝ, IsReparam T f ∧ ∀ s ∈ Icc (0:ℝ) T, v s = Pu (f s) ∧ r s = Pt (f s) := by
  have hinj : ∀ σ₁ ∈ Icc (0:ℝ) T, ∀ σ₂ ∈ Icc (0:ℝ) T,
      (Pu σ₁, Pt σ₁) = (Pu σ₂, Pt σ₂) → σ₁ = σ₂ := by
    intro σ₁ h₁ σ₂ h₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hstrict σ₁ h₁ σ₂ h₂ hlt; rw [heq] at this; exact graphLT_irrefl ζ _ this
    · have := hstrict σ₂ h₂ σ₁ h₁ hlt; rw [heq] at this; exact graphLT_irrefl ζ _ this
  -- every point of `p` is hit by `P`
  have hex : ∀ s ∈ Icc (0:ℝ) T, ∃ σ ∈ Icc (0:ℝ) T, (Pu σ, Pt σ) = (v s, r s) := by
    intro s hs
    have : (v s, r s) ∈ extGraph ζ := by rw [← hp.2.2.1]; exact ⟨s, hs, rfl⟩
    rw [← hP.2.2.1] at this
    obtain ⟨σ, hσ, he⟩ := this
    exact ⟨σ, hσ, he⟩
  classical
  let f : ℝ → ℝ := fun s => if hs : s ∈ Icc (0:ℝ) T then (hex s hs).choose else 0
  have hfmem : ∀ s ∈ Icc (0:ℝ) T, f s ∈ Icc (0:ℝ) T := by
    intro s hs; simp only [f, dif_pos hs]; exact (hex s hs).choose_spec.1
  have hfeq : ∀ s ∈ Icc (0:ℝ) T, (Pu (f s), Pt (f s)) = (v s, r s) := by
    intro s hs; simp only [f, dif_pos hs]; exact (hex s hs).choose_spec.2
  have hsurj : ∀ σ ∈ Icc (0:ℝ) T, ∃ s ∈ Icc (0:ℝ) T, f s = σ := by
    intro σ hσ
    have : (Pu σ, Pt σ) ∈ extGraph ζ := by rw [← hP.2.2.1]; exact ⟨σ, hσ, rfl⟩
    rw [← hp.2.2.1] at this
    obtain ⟨s, hs, he⟩ := this
    exact ⟨s, hs, hinj _ (hfmem s hs) _ hσ (by rw [hfeq s hs]; exact he)⟩
  have hmono : MonotoneOn f (Icc 0 T) := by
    intro s₁ hs₁ s₂ hs₂ hle
    by_contra hc
    push Not at hc
    have h1 := hstrict _ (hfmem s₂ hs₂) _ (hfmem s₁ hs₁) hc
    rw [hfeq s₁ hs₁, hfeq s₂ hs₂] at h1
    exact graphLE_not_LT ζ (hp.2.2.2 s₁ hs₁ s₂ hs₂ hle) h1
  have hT0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
  have hzero : f 0 = 0 := by
    obtain ⟨s, hs, hfs⟩ := hsurj 0 hT0
    have := hmono hT0 hs hs.1
    exact le_antisymm (hfs ▸ this) (hfmem 0 hT0).1
  have htop : f T = T := by
    obtain ⟨s, hs, hfs⟩ := hsurj T hTT
    have := hmono hs hTT hs.2
    exact le_antisymm (hfmem T hTT).2 (hfs ▸ this)
  -- continuity via the closed embedding `P|[0,T]`
  have hcont : ContinuousOn f (Icc 0 T) := by
    let K := Icc (0:ℝ) T
    let e : K → ℝ × ℝ := fun σ => (Pu σ, Pt σ)
    have he : Continuous e :=
      (hP.1.prodMk hP.2.1).restrict
    have heinj : Function.Injective e := fun a b hab => Subtype.ext (hinj a a.2 b b.2 hab)
    have hemb := he.isClosedEmbedding heinj
    let g : K → K := fun s => ⟨f s, hfmem s s.2⟩
    have hg : Continuous g := by
      rw [hemb.isInducing.continuous_iff]
      have : e ∘ g = fun s : K => (v s, r s) := by
        funext s; exact hfeq s s.2
      rw [this]
      exact (hp.1.prodMk hp.2.1).restrict
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_subtype_val.comp hg
  refine ⟨f, ⟨hcont, hmono, hzero, htop⟩, fun s hs => ?_⟩
  have := hfeq s hs
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

section matching

variable {f f' : ℝ → ℝ}

/-- The matching set at level `y`. -/
def matchSet (T : ℝ) (f f' : ℝ → ℝ) (y : ℝ) : Set ℝ :=
  {s ∈ Icc (max 0 (y - T)) (min T y) | f s ≤ f' (y - s)}

/-- The matching function `μ(y) = sup A_y`. -/
noncomputable def mu (T : ℝ) (f f' : ℝ → ℝ) (y : ℝ) : ℝ := sSup (matchSet T f f' y)

variable (hT : 0 < T) (hf : IsReparam T f) (hf' : IsReparam T f')
include hT hf hf'

lemma lo_mem {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) : max 0 (y - T) ∈ matchSet T f f' y := by
  have hy1 := hy.1; have hy2 := hy.2
  have hmf := hf.mapsTo hT.le
  have hmf' := hf'.mapsTo hT.le
  refine ⟨⟨le_rfl, max_le (le_min hT.le hy.1) (le_min (by linarith) (by linarith))⟩, ?_⟩
  rcases le_total y T with hyT | hyT
  · rw [max_eq_left (by linarith), sub_zero, hf.zero]
    exact (hmf' ⟨hy.1, hyT⟩).1
  · rw [max_eq_right (by linarith), show y - (y - T) = T by ring, hf'.top]
    exact (hmf ⟨by linarith, by linarith [hy.2]⟩).2

lemma mu_mem_Icc {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) :
    mu T f f' y ∈ Icc (max 0 (y - T)) (min T y) := by
  have hne : (matchSet T f f' y).Nonempty := ⟨_, lo_mem hT hf hf' hy⟩
  constructor
  · exact le_csSup ⟨min T y, fun x hx => hx.1.2⟩ (lo_mem hT hf hf' hy)
  · exact csSup_le hne (fun x hx => hx.1.2)

lemma mu_ge {y s : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hs : s ∈ matchSet T f f' y) :
    s ≤ mu T f f' y :=
  le_csSup ⟨min T y, fun x hx => hx.1.2⟩ hs

lemma mu_eq {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) : f (mu T f f' y) = f' (y - mu T f f' y) := by
  have hy1 := hy.1; have hy2 := hy.2
  have hmf := hf.mapsTo hT.le
  have hmf' := hf'.mapsTo hT.le
  set a := max 0 (y - T)
  set b := min T y
  have hab : a ≤ b := max_le (le_min hT.le hy.1) (le_min (by linarith) (by linarith))
  have hsub : ∀ s ∈ Icc a b, s ∈ Icc 0 T ∧ y - s ∈ Icc 0 T := by
    intro s hs
    refine ⟨⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩,
      ⟨by linarith [hs.2, min_le_right T y], by linarith [hs.1, le_max_right 0 (y - T)]⟩⟩
  -- `g s = f' (y - s) - f s` is continuous and antitone on `[a,b]`
  set g : ℝ → ℝ := fun s => f' (y - s) - f s
  have hgc : ContinuousOn g (Icc a b) := by
    apply ContinuousOn.sub
    · exact hf'.cont.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => (hsub s hs).2)
    · exact hf.cont.mono (fun s hs => (hsub s hs).1)
  have hganti : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → g s' ≤ g s := by
    intro s hs s' hs' hle
    have h1 := hf.mono (hsub s hs).1 (hsub s' hs').1 hle
    have h2 := hf'.mono (hsub s' hs').2 (hsub s hs).2 (by linarith)
    simp only [g]; linarith
  have hga : 0 ≤ g a := by
    have := (lo_mem hT hf hf' hy).2; simp only [g]; linarith
  have hgb : g b ≤ 0 := by
    simp only [g]
    rcases le_total T y with hTy | hTy
    · rw [show b = T from min_eq_left hTy, hf.top]
      have hyT : y - T ∈ Icc (0:ℝ) T := ⟨by linarith, by linarith⟩
      have := (hmf' hyT).2; linarith
    · rw [show b = y from min_eq_right hTy, sub_self, hf'.zero]
      have := (hmf ⟨hy.1, hTy⟩).1; linarith
  obtain ⟨c, hc, hgc0⟩ := intermediate_value_Icc' hab hgc ⟨hgb, hga⟩
  have hμ := mu_mem_Icc hT hf hf' hy
  have hcmem : c ∈ matchSet T f f' y := ⟨hc, by simp only [g] at hgc0; linarith⟩
  have hcμ := mu_ge hT hf hf' hy hcmem
  -- `μ` belongs to the (closed) matching set
  have hclosed : IsClosed (matchSet T f f' y) := by
    have : matchSet T f f' y = Icc a b ∩ g ⁻¹' (Ici 0) := by
      ext s; simp only [matchSet, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, g]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    rw [this]; exact hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hμmem : mu T f f' y ∈ matchSet T f f' y :=
    hclosed.csSup_mem ⟨_, lo_mem hT hf hf' hy⟩ ⟨min T y, fun x hx => hx.1.2⟩
  have h1 := hganti c hc _ hμ hcμ
  have h2 := hμmem.2
  simp only [g] at h1 hgc0
  linarith

lemma mu_mono {y y' : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hy' : y' ∈ Icc 0 (2 * T)) (hle : y ≤ y') :
    mu T f f' y ≤ mu T f f' y' := by
  have hμ := mu_mem_Icc hT hf hf' hy
  have hμ' := mu_mem_Icc hT hf hf' hy'
  by_cases hc : y' - T ≤ mu T f f' y
  · apply mu_ge hT hf hf' hy'
    refine ⟨⟨max_le (le_trans (le_max_left _ _) hμ.1) hc,
      le_min (le_trans hμ.2 (min_le_left _ _)) (le_trans hμ.2 (le_trans (min_le_right _ _) hle))⟩, ?_⟩
    have hs : mu T f f' y ∈ Icc 0 T :=
      ⟨le_trans (le_max_left _ _) hμ.1, le_trans hμ.2 (min_le_left _ _)⟩
    rw [mu_eq hT hf hf' hy]
    apply hf'.mono ⟨by linarith [hμ.2, min_le_right T y], by linarith [hμ.1, le_max_right 0 (y - T)]⟩
      ⟨by linarith [hμ.2, min_le_right T y], by linarith⟩ (by linarith)
  · push Not at hc
    linarith [hμ'.1, le_max_right 0 (y' - T)]

lemma mu_lip {y y' : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hy' : y' ∈ Icc 0 (2 * T)) (hle : y ≤ y') :
    mu T f f' y' ≤ mu T f f' y + (y' - y) := by
  have hμ := mu_mem_Icc hT hf hf' hy
  have hμ' := mu_mem_Icc hT hf hf' hy'
  set s := mu T f f' y' - (y' - y)
  by_cases hs0 : s < 0
  · linarith [hμ.1, le_max_left 0 (y - T)]
  push Not at hs0
  have hsT : y - T ≤ s := by linarith [hμ'.1, le_max_right 0 (y' - T)]
  have hsb : s ≤ min T y := le_min (by linarith [hμ'.2, min_le_left T y'])
    (by linarith [hμ'.2, min_le_right T y'])
  have hsmem : s ∈ matchSet T f f' y := by
    refine ⟨⟨max_le hs0 hsT, hsb⟩, ?_⟩
    have hμ'01 : mu T f f' y' ∈ Icc 0 T :=
      ⟨le_trans (le_max_left _ _) hμ'.1, le_trans hμ'.2 (min_le_left _ _)⟩
    have h1 := hf.mono ⟨hs0, le_trans hsb (min_le_left _ _)⟩ hμ'01 (by linarith)
    have h2 := mu_eq hT hf hf' hy'
    have : y - s = y' - mu T f f' y' := by ring
    rw [this]; linarith
  have := mu_ge hT hf hf' hy hsmem
  linarith

/-- Two reparametrizations can be matched by two further reparametrizations. -/
lemma match_reparam :
    ∃ l₁ l₂ : ℝ → ℝ, IsReparam T l₁ ∧ IsReparam T l₂ ∧
      ∀ x ∈ Icc (0:ℝ) T, f (l₁ x) = f' (l₂ x) := by
  have h2 : ∀ x ∈ Icc (0:ℝ) T, 2 * x ∈ Icc 0 (2 * T) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlipabs : ∀ x ∈ Icc (0:ℝ) T, ∀ x' ∈ Icc (0:ℝ) T,
      |mu T f f' (2 * x') - mu T f f' (2 * x)| ≤ 2 * |x' - x| := by
    intro x hx x' hx'
    rcases le_total x x' with hle | hle
    · have a1 := mu_mono hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
      have a2 := mu_lip hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have a1 := mu_mono hT hf hf' (h2 x' hx') (h2 x hx) (by linarith)
      have a2 := mu_lip hT hf hf' (h2 x' hx') (h2 x hx) (by linarith)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hcont : ContinuousOn (fun x => mu T f f' (2 * x)) (Icc 0 T) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun x' hx' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have := hlipabs x hx x' hx'
    linarith
  have hT0 : (0:ℝ) ∈ Icc 0 (2 * T) := ⟨le_rfl, by linarith⟩
  have h2T : 2 * T ∈ Icc 0 (2 * T) := ⟨by linarith, le_rfl⟩
  have hμ0 : mu T f f' (2 * 0) = 0 := by
    have := mu_mem_Icc hT hf hf' (show 2 * (0:ℝ) ∈ Icc 0 (2 * T) by simpa using hT0)
    have h1 : max 0 (2 * (0:ℝ) - T) = 0 := by rw [max_eq_left]; linarith
    have h2 : min T (2 * (0:ℝ)) = 0 := by rw [min_eq_right] <;> linarith
    rw [h1, h2] at this; exact le_antisymm this.2 this.1
  have hμT : mu T f f' (2 * T) = T := by
    have := mu_mem_Icc hT hf hf' h2T
    have h1 : max 0 (2 * T - T) = T := by rw [max_eq_right] <;> linarith
    have h2 : min T (2 * T) = T := by rw [min_eq_left]; linarith
    rw [h1, h2] at this; exact le_antisymm this.2 this.1
  refine ⟨fun x => mu T f f' (2 * x), fun x => 2 * x - mu T f f' (2 * x), ⟨hcont, ?_, hμ0, hμT⟩,
    ⟨(continuousOn_const.mul continuousOn_id).sub hcont, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx x' hx' hle
    exact mu_mono hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
  · intro x hx x' hx' hle
    have := mu_lip hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
    linarith
  · show 2 * 0 - mu T f f' (2 * 0) = 0
    rw [hμ0]; ring
  · show 2 * T - mu T f f' (2 * T) = T
    rw [hμT]; ring
  · intro x hx
    exact mu_eq hT hf hf' (h2 x hx)

end matching

lemma dM1_le_of_param {ξ ζ : DPath T} {u t v r : ℝ → ℝ} (hp : IsParam ξ u t) (hq : IsParam ζ v r) :
    dM1 ξ ζ ≤ supDist T u v + supDist T t r := by
  unfold dM1
  exact iInf_le_of_le u <| iInf_le_of_le t <| iInf_le_of_le v <| iInf_le_of_le r <|
    iInf_le_of_le hp <| iInf_le_of_le hq le_rfl

/-- `d(ξ,ξ) = 0` as soon as `ξ` has a parametrization. -/
lemma dM1_self_of_param {ξ : DPath T} {u t : ℝ → ℝ} (hp : IsParam ξ u t) : dM1 ξ ξ = 0 :=
  le_antisymm (by simpa [supDist_self] using dM1_le_of_param hp hp) (zero_le)

/-- The triangle inequality, as soon as the middle path has a strictly increasing
parametrization. -/
lemma dM1_triangle_of_strict (hT : 0 < T) {ξ ζ η : DPath T} {Pu Pt : ℝ → ℝ}
    (hP : IsParam ζ Pu Pt)
    (hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ζ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂)) :
    dM1 ξ η ≤ dM1 ξ ζ + dM1 ζ η := by
  have core : ∀ u1 t1 v1 r1 v2 r2 w2 q2 : ℝ → ℝ, IsParam ξ u1 t1 → IsParam ζ v1 r1 →
      IsParam ζ v2 r2 → IsParam η w2 q2 →
      dM1 ξ η ≤ (supDist T u1 v1 + supDist T t1 r1) + (supDist T v2 w2 + supDist T r2 q2) := by
    intro u1 t1 v1 r1 v2 r2 w2 q2 hp1 hq1 hq2 hp2
    obtain ⟨f1, hf1, hf1e⟩ := factor_through hT hP hstrict hq1
    obtain ⟨f2, hf2, hf2e⟩ := factor_through hT hP hstrict hq2
    obtain ⟨l1, l2, hl1, hl2, hl⟩ := match_reparam hT hf1 hf2
    have hm1 := hl1.mapsTo hT.le
    have hm2 := hl2.mapsTo hT.le
    have hv : ∀ x ∈ Icc (0:ℝ) T, (v1 ∘ l1) x = (v2 ∘ l2) x := by
      intro x hx
      simp only [Function.comp]
      rw [(hf1e _ (hm1 hx)).1, (hf2e _ (hm2 hx)).1, hl x hx]
    have hr : ∀ x ∈ Icc (0:ℝ) T, (r1 ∘ l1) x = (r2 ∘ l2) x := by
      intro x hx
      simp only [Function.comp]
      rw [(hf1e _ (hm1 hx)).2, (hf2e _ (hm2 hx)).2, hl x hx]
    have hcomp := dM1_le_of_param (hp1.comp hl1 hT.le) (hp2.comp hl2 hT.le)
    have e1 : supDist T (u1 ∘ l1) (w2 ∘ l2) ≤ supDist T u1 v1 + supDist T v2 w2 := by
      calc supDist T (u1 ∘ l1) (w2 ∘ l2)
          ≤ supDist T (u1 ∘ l1) (v1 ∘ l1) + supDist T (v1 ∘ l1) (w2 ∘ l2) := supDist_triangle _ _ _
        _ = supDist T (u1 ∘ l1) (v1 ∘ l1) + supDist T (v2 ∘ l2) (w2 ∘ l2) := by
            rw [supDist_congr hv (fun _ _ => rfl)]
        _ ≤ _ := add_le_add (supDist_comp_le hm1) (supDist_comp_le hm2)
    have e2 : supDist T (t1 ∘ l1) (q2 ∘ l2) ≤ supDist T t1 r1 + supDist T r2 q2 := by
      calc supDist T (t1 ∘ l1) (q2 ∘ l2)
          ≤ supDist T (t1 ∘ l1) (r1 ∘ l1) + supDist T (r1 ∘ l1) (q2 ∘ l2) := supDist_triangle _ _ _
        _ = supDist T (t1 ∘ l1) (r1 ∘ l1) + supDist T (r2 ∘ l2) (q2 ∘ l2) := by
            rw [supDist_congr hr (fun _ _ => rfl)]
        _ ≤ _ := add_le_add (supDist_comp_le hm1) (supDist_comp_le hm2)
    calc dM1 ξ η ≤ _ := hcomp
      _ ≤ (supDist T u1 v1 + supDist T v2 w2) + (supDist T t1 r1 + supDist T r2 q2) :=
          add_le_add e1 e2
      _ = _ := by ring
  unfold dM1
  simp only [ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intro v2 r2 w2 q2 hq2 hp2 u1 t1 v1 r1 hp1 hq1
  have := core u1 t1 v1 r1 v2 r2 w2 q2 hp1 hq1 hq2 hp2
  unfold dM1 at this
  exact this

end ReflectedRWLDP.SamplePath

end Sec_ParamTri

section Sec_ParamExist

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

/-- Small jumps near any time. -/
lemma jump_small_near (ξ : DPath T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) T, s ≠ t → |s - t| < δ → |jump ξ s| < ε := by
  obtain ⟨δr, hδr, hR⟩ := GoodClock.right_ctrl ξ ht (by positivity : (0:ℝ) < ε / 3)
  obtain ⟨δl, hδl, hL⟩ := GoodClock.left_ctrl ξ ht (by positivity : (0:ℝ) < ε / 3)
  refine ⟨min δr δl, lt_min hδr hδl, fun s hs hne hd => ?_⟩
  have hd1 : |s - t| < δr := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : |s - t| < δl := lt_of_lt_of_le hd (min_le_right _ _)
  rw [abs_lt] at hd1 hd2
  unfold jump
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨h1, h2⟩ := hL s ⟨hs.1, hlt⟩ (by linarith)
    calc |ξ s - leftLim0 ξ s| ≤ |ξ s - leftLim0 ξ t| + |leftLim0 ξ s - leftLim0 ξ t| := by
          rw [abs_sub_comm (leftLim0 ξ s)]; exact abs_sub_le _ _ _
      _ < ε := by linarith
  · obtain ⟨h1, h2⟩ := hR s ⟨hgt, hs.2⟩ (by linarith)
    calc |ξ s - leftLim0 ξ s| ≤ |ξ s - ξ t| + |leftLim0 ξ s - ξ t| := by
          rw [abs_sub_comm (leftLim0 ξ s)]; exact abs_sub_le _ _ _
      _ < ε := by linarith

lemma countable_bigJumps (ξ : DPath T) {ε : ℝ} (hε : 0 < ε) :
    {t ∈ Icc (0:ℝ) T | ε ≤ |jump ξ t|}.Countable := by
  set S := {t ∈ Icc (0:ℝ) T | ε ≤ |jump ξ t|}
  have hδ : ∀ t ∈ S, ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) T, s ≠ t → |s - t| < δ → |jump ξ s| < ε :=
    fun t ht => jump_small_near ξ ht.1 hε
  choose! δ hδpos hδprop using hδ
  have hq : ∀ t ∈ S, ∃ q : ℚ, t - δ t < q ∧ (q : ℝ) < t := by
    intro t ht
    exact exists_rat_btwn (by linarith [hδpos t ht])
  choose! q hq1 using hq
  refine MapsTo.countable_of_injOn (mapsTo_univ q S) ?_ countable_univ
  intro t ht t' ht' heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hq1 t ht
    have h2 := hq1 t' ht'
    rw [heq] at h1
    have := hδprop t' ht' t ht.1 hne (by rw [abs_lt]; constructor <;> linarith [h1.2, h2.1])
    linarith [ht.2]
  · have h1 := hq1 t ht
    have h2 := hq1 t' ht'
    rw [heq] at h1
    have := hδprop t ht t' ht'.1 (Ne.symm hne) (by rw [abs_lt]; constructor <;> linarith [h1.1, h2.2])
    linarith [ht'.2]

lemma countable_jumps (ξ : DPath T) : {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0}.Countable := by
  have : {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0} =
      ⋃ n : ℕ, {t ∈ Icc (0:ℝ) T | 1 / ((n:ℝ) + 1) ≤ |jump ξ t|} := by
    ext t
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨ht, hj⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hj)
      exact ⟨n, ht, hn.le⟩
    · rintro ⟨n, ht, hn⟩
      refine ⟨ht, fun hj => ?_⟩
      rw [hj, abs_zero] at hn
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith
  rw [this]
  exact countable_iUnion fun n => countable_bigJumps ξ (by positivity)

/-- Summable positive weights on the jump set. -/
lemma exists_weight (ξ : DPath T) :
    ∃ w : ℝ → ℝ, Summable w ∧ (∀ t, 0 ≤ w t) ∧
      ∀ t, (0 < w t ↔ t ∈ Icc (0:ℝ) T ∧ jump ξ t ≠ 0) := by
  set J := {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0}
  have hJ := countable_jumps ξ
  letI : Encodable J := hJ.toEncodable
  classical
  let w0 : ℝ → ℝ := fun t => if h : t ∈ J then (1 / 2 : ℝ) ^ (Encodable.encode (⟨t, h⟩ : J)) else 0
  refine ⟨J.indicator w0, ?_, ?_, ?_⟩
  · rw [← summable_subtype_iff_indicator]
    have : (w0 ∘ Subtype.val : J → ℝ) = fun j : J => (1 / 2 : ℝ) ^ (Encodable.encode j) := by
      funext j; simp only [Function.comp, w0, dif_pos j.2]
    rw [this]
    exact summable_geometric_two.comp_injective Encodable.encode_injective
  · intro t
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]; simp only [w0, dif_pos h]; positivity
    · rw [indicator_of_notMem h]
  · intro t
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]; simp only [w0, dif_pos h]
      exact ⟨fun _ => h, fun _ => by positivity⟩
    · rw [indicator_of_notMem h]
      exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

/-- The weighted clock `G(t) = t + ∑_{j ≤ t} w(j)`. -/
noncomputable def wClock (w : ℝ → ℝ) (t : ℝ) : ℝ := t + ∑' j, (Iic t).indicator w j

/-- Its left limit `G(t-) = t + ∑_{j < t} w(j)`. -/
noncomputable def wClockLeft (w : ℝ → ℝ) (t : ℝ) : ℝ := t + ∑' j, (Iio t).indicator w j

lemma goodClock_of_weight (ξ : DPath T) (hT : 0 < T) {w : ℝ → ℝ} (hw : Summable w)
    (hw0 : ∀ t, 0 ≤ w t) (hwpos : ∀ t, (0 < w t ↔ t ∈ Icc (0:ℝ) T ∧ jump ξ t ≠ 0)) :
    GoodClock ξ (wClock w) (wClockLeft w) := by
  have hsum : ∀ A : Set ℝ, Summable (A.indicator w) := fun A => hw.indicator A
  have hind0 : ∀ A : Set ℝ, ∀ j, 0 ≤ A.indicator w j := fun A j => indicator_nonneg (fun j _ => hw0 j) j
  have hmonoind : ∀ A B : Set ℝ, A ⊆ B → ∑' j, A.indicator w j ≤ ∑' j, B.indicator w j :=
    fun A B hAB => (hsum A).tsum_le_tsum (fun j => indicator_le_indicator_of_subset hAB
      (fun j => hw0 j) j) (hsum B)
  have hbound : ∀ A : Set ℝ, ∀ j, ‖A.indicator w j‖ ≤ w j := by
    intro A j
    rw [Real.norm_eq_abs, abs_of_nonneg (hind0 A j)]
    exact indicator_le_self' (fun j _ => hw0 j) j
  -- right-continuity of the sum
  have hrc : ∀ t, Tendsto (fun s => ∑' j, (Iic s).indicator w j) (𝓝[Ici t] t)
      (𝓝 (∑' j, (Iic t).indicator w j)) := by
    intro t
    refine tendsto_tsum_of_dominated_convergence hw (fun k => ?_)
      (Eventually.of_forall fun s k => hbound _ k)
    rcases le_or_gt k t with hkt | hkt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_mem (show k ∈ Iic t from hkt),
        indicator_of_mem (show k ∈ Iic s from le_trans hkt hs)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hkt)] with s hs
      rw [indicator_of_notMem (fun h => (not_le.mpr hkt) (mem_Iic.mp h)),
        indicator_of_notMem (fun h => (not_le.mpr hs) (mem_Iic.mp h))]
  have hlc : ∀ t, Tendsto (fun s => ∑' j, (Iic s).indicator w j) (𝓝[<] t)
      (𝓝 (∑' j, (Iio t).indicator w j)) := by
    intro t
    refine tendsto_tsum_of_dominated_convergence hw (fun k => ?_)
      (Eventually.of_forall fun s k => hbound _ k)
    rcases lt_or_ge k t with hkt | hkt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hkt] with s hs
      rw [indicator_of_mem (show k ∈ Iio t from hkt),
        indicator_of_mem (show k ∈ Iic s from hs.1.le)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_notMem (fun h => (not_lt.mpr hkt) (mem_Iio.mp h)),
        indicator_of_notMem (fun h => (not_le.mpr (lt_of_lt_of_le hs hkt)) (mem_Iic.mp h))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Gm0
    unfold wClockLeft
    rw [zero_add]
    have : ∀ j, (Iio (0:ℝ)).indicator w j = 0 := by
      intro j
      by_cases hj : j < 0
      · rw [indicator_of_mem (mem_Iio.mpr hj)]
        by_contra hne
        have := (hwpos j).mp (lt_of_le_of_ne (hw0 j) (Ne.symm hne))
        linarith [this.1.1]
      · rw [indicator_of_notMem (fun h => hj (mem_Iio.mp h))]
    simp [this]
  · -- G0
    unfold wClock; rw [zero_add]; exact tsum_nonneg (hind0 _)
  · -- grow
    intro s hs t ht hst
    unfold wClock
    have := hmonoind (Iic s) (Iic t) (Iic_subset_Iic.mpr hst)
    linarith
  · -- rc
    intro t ht
    unfold wClock
    exact (continuousWithinAt_id).add (hrc t)
  · -- Gm_ge
    intro t ht s hs
    unfold wClock wClockLeft
    have := hmonoind (Iic s) (Iio t) (Iic_subset_Iio.mpr hs.2)
    linarith [hs.2]
  · -- Gm_approx
    intro t ht ε hε
    have hlim : Tendsto (wClock w) (𝓝[<] t) (𝓝 (wClockLeft w t)) := by
      unfold wClock wClockLeft
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).add (hlc t)
    have hev : ∀ᶠ s in 𝓝[<] t, wClockLeft w t - ε < wClock w s ∧ s ∈ Ico 0 t := by
      refine (hlim.eventually (lt_mem_nhds (by linarith))).and ?_
      filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact ⟨hs.1.le, hs.2⟩
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    exact ⟨s, hs2, hs1⟩
  · -- jump_iff
    intro t ht
    have hsplit : ∀ j, (Iic t).indicator w j = (Iio t).indicator w j + (if j = t then w t else 0) := by
      intro j
      rcases lt_trichotomy j t with hjt | hjt | hjt
      · rw [indicator_of_mem (show j ∈ Iic t from hjt.le), indicator_of_mem (show j ∈ Iio t from hjt),
          if_neg hjt.ne, add_zero]
      · subst hjt
        rw [indicator_of_mem (mem_Iic.mpr le_rfl),
          indicator_of_notMem (fun h => lt_irrefl j (mem_Iio.mp h)), if_pos rfl, zero_add]
      · rw [indicator_of_notMem (fun h => (not_le.mpr hjt) (mem_Iic.mp h)),
          indicator_of_notMem (fun h => (not_lt.mpr hjt.le) (mem_Iio.mp h)), if_neg hjt.ne', add_zero]
    have hsumeq : ∑' j, (Iic t).indicator w j = ∑' j, (Iio t).indicator w j + w t := by
      rw [tsum_congr hsplit, (hsum _).tsum_add (summable_of_ne_finset_zero (s := {t})
        (fun j hj => by rw [Finset.mem_singleton] at hj; rw [if_neg hj])), tsum_ite_eq]
    unfold wClock wClockLeft
    rw [hsumeq]
    constructor
    · intro h; have := (hwpos t).mp (by linarith); exact this.2
    · intro h; have := (hwpos t).mpr ⟨ht, h⟩; linarith

/-- Every path of `𝔻[0,T]` has a strictly increasing parametrization. -/
lemma exists_strict_param (ξ : DPath T) (hT : 0 < T) :
    ∃ Pu Pt : ℝ → ℝ, IsParam ξ Pu Pt ∧
      ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
        graphLT ξ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂) := by
  obtain ⟨w, hw, hw0, hwpos⟩ := exists_weight ξ
  exact ⟨_, _, GoodClock.clock_param (goodClock_of_weight ξ hT hw hw0 hwpos) hT⟩

theorem dM1_pseudoMetric' (T : ℝ) (hT : 0 < T) :
    (∀ ξ : DPath T, dM1 ξ ξ = 0) ∧
      ∀ ξ ζ η : DPath T, dM1 ξ η ≤ dM1 ξ ζ + dM1 ζ η := by
  refine ⟨fun ξ => ?_, fun ξ ζ η => ?_⟩
  · obtain ⟨Pu, Pt, hP, -⟩ := exists_strict_param ξ hT
    exact dM1_self_of_param hP
  · obtain ⟨Pu, Pt, hP, hs⟩ := exists_strict_param ζ hT
    exact dM1_triangle_of_strict hT hP hs

end ReflectedRWLDP.SamplePath

end Sec_ParamExist

section Sec_MonoGrid

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

lemma leftLim0_mono_bounds (ξ : DPath T) (hmono : MonotoneOn ξ (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) T) :
    (∀ s ∈ Ico (0:ℝ) t, ξ s ≤ leftLim0 ξ t) ∧ leftLim0 ξ t ≤ ξ t ∧
      Tendsto ξ (𝓝[<] t) (𝓝 (leftLim0 ξ t)) := by
  obtain ⟨l, hl⟩ := ξ.2.2.1 t ht
  have hL : leftLim0 ξ t = l := by
    unfold leftLim0; rw [if_neg (ne_of_gt ht.1)]; exact leftLim_eq_of_tendsto hl
  rw [hL]
  refine ⟨fun s hs => ?_, ?_, hl⟩
  · apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
    exact hmono ⟨hs.1, by linarith [hs.2, ht.2]⟩ ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2]⟩
      hr.1.le
  · apply le_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
    exact hmono ⟨hr.1.le, by linarith [hr.2, ht.2]⟩ ⟨ht.1.le, ht.2⟩ hr.2.le

/-- The clock `G(t) = t + ξ(t)` of a nondecreasing path with `ξ(0) ≥ 0`. -/
lemma goodClock_mono (ξ : DPath T) (hmono : MonotoneOn ξ (Icc 0 T)) (h0 : 0 ≤ ξ 0) :
    GoodClock ξ (fun t => t + ξ t) (fun t => t + leftLim0 ξ t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [leftLim0]
  · simpa using h0
  · intro s hs t ht hst
    have := hmono hs ht hst
    linarith
  · intro t ht
    exact (continuousWithinAt_id).add (ξ.2.1 t ht)
  · intro t ht s hs
    have := (leftLim0_mono_bounds ξ hmono ht).1 s hs
    linarith [hs.2]
  · intro t ht ε hε
    have hlim := (leftLim0_mono_bounds ξ hmono ht).2.2
    have hev : ∀ᶠ s in 𝓝[<] t, leftLim0 ξ t - ε / 2 < ξ s ∧ s ∈ Ioo (max 0 (t - ε / 2)) t := by
      refine (hlim.eventually (lt_mem_nhds (by linarith))).and ?_
      exact Ioo_mem_nhdsLT (max_lt ht.1 (by linarith))
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    refine ⟨s, ⟨le_trans (le_max_left _ _) hs2.1.le, hs2.2⟩, ?_⟩
    linarith [le_max_right 0 (t - ε / 2), hs2.1]
  · intro t ht
    have hle : leftLim0 ξ t ≤ ξ t := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simpa [leftLim0] using h0
      · exact (leftLim0_mono_bounds ξ hmono ⟨h, ht.2⟩).2.1
    simp only [jump]
    constructor
    · intro h; intro h'; linarith
    · intro h
      rcases eq_or_lt_of_le hle with h' | h'
      · exact absurd (by linarith) h
      · linarith

/-- For the monotone clock, the space and time coordinates add up to the clock value. -/
lemma mono_uP_add_tau (ξ : DPath T) (hT : 0 ≤ T) (hmono : MonotoneOn ξ (Icc 0 T))
    (h0 : 0 ≤ ξ 0) {σ : ℝ} (hσ : σ ∈ Icc 0 (T + ξ T)) :
    GoodClock.uP ξ (fun t => t + ξ t) (fun t => t + leftLim0 ξ t) σ +
      GoodClock.tau T (fun t => t + ξ t) σ = σ := by
  have h := goodClock_mono ξ hmono h0
  set τ := GoodClock.tau T (fun t => t + ξ t) σ
  have h1 : τ + leftLim0 ξ τ ≤ σ := GoodClock.Gm_tau_le h hT hσ.1 hσ.2
  have h2 : σ ≤ τ + ξ τ := GoodClock.le_G_tau h hT hσ.2
  unfold GoodClock.uP GoodClock.frac jump
  rw [← show τ = GoodClock.tau T (fun t => t + ξ t) σ from rfl]
  simp only
  rcases eq_or_ne (ξ τ - leftLim0 ξ τ) 0 with h3 | h3
  · have : (τ + ξ τ - (τ + leftLim0 ξ τ)) = 0 := by linarith
    rw [this, div_zero, zero_mul]
    linarith
  · have : (τ + ξ τ - (τ + leftLim0 ξ τ)) = ξ τ - leftLim0 ξ τ := by ring
    rw [this, div_mul_cancel₀ _ h3]
    ring

/-- Two nondecreasing paths that agree at `0` and, to the right of every time `t`, at some time
within distance `h`, are within `M₁′` distance `2h`. -/
theorem dM1_le_of_grid (ξ ζ : DPath T) (hT : 0 < T) (hξm : MonotoneOn ξ (Icc 0 T))
    (hζm : MonotoneOn ζ (Icc 0 T)) (hξ0 : 0 ≤ ξ 0) (hζ0 : 0 ≤ ζ 0) {h : ℝ} (hh : 0 ≤ h)
    (h00 : ξ 0 = ζ 0)
    (hbr : ∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ ξ b = ζ b) :
    dM1 ξ ζ ≤ ENNReal.ofReal (2 * h) := by
  set Gξ : ℝ → ℝ := fun t => t + ξ t
  set Gζ : ℝ → ℝ := fun t => t + ζ t
  have cξ := goodClock_mono ξ hξm hξ0
  have cζ := goodClock_mono ζ hζm hζ0
  have hTT : ξ T = ζ T := by
    obtain ⟨b, hb, -, hbe⟩ := hbr T ⟨hT, le_rfl⟩
    rwa [le_antisymm hb.2 hb.1] at hbe
  have hGT : Gξ T = Gζ T := by simp only [Gξ, Gζ, hTT]
  -- comparison of the two time changes
  have key : ∀ (α β : DPath T), MonotoneOn α (Icc 0 T) → MonotoneOn β (Icc 0 T) → 0 ≤ α 0 →
      0 ≤ β 0 → α 0 = β 0 → (∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ α b = β b) →
      ∀ σ ∈ Icc 0 (T + α T),
        GoodClock.tau T (fun t => t + β t) σ ≤ GoodClock.tau T (fun t => t + α t) σ + h := by
    intro α β hαm hβm hα0 hβ0 hab0 hbrab σ hσ
    have cα := goodClock_mono α hαm hα0
    have cβ := goodClock_mono β hβm hβ0
    set t := GoodClock.tau T (fun t => t + α t) σ
    have htmem : t ∈ Icc 0 T := GoodClock.tau_mem cα hT.le hσ.2
    have hσt : σ ≤ t + α t := GoodClock.le_G_tau cα hT.le hσ.2
    rcases eq_or_lt_of_le htmem.1 with h0 | hpos
    · have : σ ≤ 0 + β 0 := by rw [← hab0]; rw [← h0] at hσt; exact hσt
      have := GoodClock.tau_le cβ hT.le ⟨le_rfl, hT.le⟩ this
      rw [← h0]; linarith
    · obtain ⟨b, hb, hbt, hbe⟩ := hbrab t ⟨hpos, htmem.2⟩
      have h1 : σ ≤ b + β b := by
        have := GoodClock.G_mono cα htmem ⟨by linarith [hb.1], hb.2⟩ hb.1
        rw [← hbe]; linarith
      have := GoodClock.tau_le cβ hT.le ⟨by linarith [hb.1], hb.2⟩ h1
      linarith
  have hbr' : ∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ ζ b = ξ b := by
    intro t ht; obtain ⟨b, hb, h1, h2⟩ := hbr t ht; exact ⟨b, hb, h1, h2.symm⟩
  have hτ : ∀ σ ∈ Icc 0 (T + ξ T),
      |GoodClock.tau T Gξ σ - GoodClock.tau T Gζ σ| ≤ h := by
    intro σ hσ
    have e1 := key ξ ζ hξm hζm hξ0 hζ0 h00 hbr σ hσ
    have e2 := key ζ ξ hζm hξm hζ0 hξ0 h00.symm hbr' σ (by rw [← hTT]; exact hσ)
    rw [abs_le]; constructor <;> linarith
  -- the two clock parametrizations
  obtain ⟨pξ, -⟩ := GoodClock.clock_param cξ hT
  obtain ⟨pζ, -⟩ := GoodClock.clock_param cζ hT
  have hc : 0 < (T + ξ T) / T :=
    div_pos (by linarith [hξm ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le]) hT
  have hσmem : ∀ s ∈ Icc (0:ℝ) T, s * ((T + ξ T) / T) ∈ Icc 0 (T + ξ T) := by
    intro s hs
    refine ⟨mul_nonneg hs.1 hc.le, ?_⟩
    calc s * ((T + ξ T) / T) ≤ T * ((T + ξ T) / T) := mul_le_mul_of_nonneg_right hs.2 hc.le
      _ = T + ξ T := by field_simp
  have hle := dM1_le_of_param pξ pζ
  refine le_trans hle ?_
  rw [two_mul, ENNReal.ofReal_add hh hh]
  apply add_le_add
  · unfold supDist
    refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
    simp only [GoodClock.Pu]
    rw [← hTT]
    have a1 := mono_uP_add_tau ξ hT.le hξm hξ0 (hσmem s hs)
    have a2 := mono_uP_add_tau ζ hT.le hζm hζ0 (show s * ((T + ξ T) / T) ∈ Icc 0 (T + ζ T) by
      rw [← hTT]; exact hσmem s hs)
    have a3 := hτ _ (hσmem s hs)
    rw [abs_le] at a3 ⊢
    constructor <;> linarith [a3.1, a3.2]
  · unfold supDist
    refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
    simp only [GoodClock.Pt]
    rw [← hTT]
    exact hτ _ (hσmem s hs)

end ReflectedRWLDP.SamplePath

end Sec_MonoGrid

section Sec_ChainProb

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma integrable_exp_of_expMoment {P : Measure Ω} {V : Ω → ℝ} (hV : Measurable V) {θ : ℝ}
    (h : expMoment P V θ < ⊤) : Integrable (fun ω => Real.exp (θ * V ω)) P := by
  refine ⟨(measurable_exp.comp (hV.const_mul θ)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have : ∀ ω, ‖Real.exp (θ * V ω)‖ₑ = ENNReal.ofReal (Real.exp (θ * V ω)) := fun ω =>
    Real.enorm_of_nonneg (Real.exp_pos _).le
  simp_rw [this]
  exact h

/-- Under the standing assumptions there is `θ > 0` with `E e^{θ U} < 1`. -/
lemma exists_mgf_lt_one {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∃ θ > 0, Integrable (fun ω => Real.exp (θ * U 0 ω)) P ∧ mgf (U 0) P θ < 1 := by
  haveI := h.isProbability
  obtain ⟨hm, hp⟩ := h.assumption_2_1
  -- a positive exponent with finite moment
  obtain ⟨θ0, hθ0⟩ : ∃ θ0 : ℝ, 0 < θ0 ∧ expMoment P (U 0) θ0 < ⊤ := by
    unfold thetaPlus at hp
    obtain ⟨θ, hθ⟩ := lt_iSup_iff.mp hp
    obtain ⟨hfin, hθ'⟩ := lt_iSup_iff.mp hθ
    exact ⟨θ, by exact_mod_cast hθ', hfin⟩
  obtain ⟨θ1, hθ1⟩ : ∃ θ1 : ℝ, θ1 < 0 ∧ expMoment P (U 0) θ1 < ⊤ := by
    unfold thetaMinus at hm
    obtain ⟨θ, hθ⟩ := iInf_lt_iff.mp hm
    obtain ⟨hfin, hθ'⟩ := iInf_lt_iff.mp hθ
    exact ⟨θ, by exact_mod_cast hθ', hfin⟩
  have hU := h.measurable 0
  have hi0 := integrable_exp_of_expMoment hU hθ0.2
  have hi1 := integrable_exp_of_expMoment hU hθ1.2
  have hsub : Icc θ1 θ0 ⊆ integrableExpSet (U 0) P := by
    intro t ht
    exact (convex_integrableExpSet (X := U 0) (μ := P)).segment_subset hi1 hi0
      (by rw [segment_eq_Icc (by linarith [hθ0.1, hθ1.1])]; exact ht)
  have hint : (0:ℝ) ∈ interior (integrableExpSet (U 0) P) :=
    mem_interior.mpr ⟨Ioo θ1 θ0, fun t ht => hsub (Ioo_subset_Icc_self ht), isOpen_Ioo,
      ⟨hθ1.1, hθ0.1⟩⟩
  have hd : HasDerivAt (mgf (U 0) P) (∫ ω, U 0 ω ∂P) 0 := by
    have := hasDerivAt_mgf hint
    simpa using this
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hev : ∀ᶠ θ in 𝓝[>] (0:ℝ), slope (mgf (U 0) P) 0 θ < 0 ∧ θ ∈ Ioo 0 θ0 := by
    refine ((hd.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))).eventually
      (gt_mem_nhds h.mean_neg)).and (Ioo_mem_nhdsGT hθ0.1)
  obtain ⟨θ, hs, hθ⟩ := hev.exists
  refine ⟨θ, hθ.1, hsub ⟨by linarith [hθ1.1, hθ.1], hθ.2.le⟩, ?_⟩
  rw [slope_def_field, sub_zero, mgf_zero] at hs
  have := (div_neg_iff.mp hs)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith [hθ.1]
  · linarith

/-- Chernoff bound for a block of `m` consecutive increments. -/
lemma exists_rho {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ a m : ℕ,
      P {ω | 0 < ∑ i ∈ Finset.range m, U (a + i) ω} ≤ ENNReal.ofReal (ρ ^ m) := by
  haveI := h.isProbability
  obtain ⟨θ, hθ, hint, hlt⟩ := exists_mgf_lt_one h
  refine ⟨mgf (U 0) P θ, mgf_pos hint, hlt, fun a m => ?_⟩
  set s : Finset ℕ := (Finset.range m).map ⟨(a + ·), add_right_injective a⟩
  have hsum : ∀ ω, ∑ i ∈ Finset.range m, U (a + i) ω = (∑ j ∈ s, U j) ω := by
    intro ω
    simp [s, Finset.sum_apply, Finset.sum_map]
  have hintU : ∀ i, Integrable (fun ω => Real.exp (θ * U i ω)) P := by
    intro i
    have hid := h.identDistrib i
    have hcomp := hid.comp (measurable_exp.comp (measurable_const_mul θ))
    exact (hcomp.integrable_iff).mpr hint
  have hmgf : ∀ i, mgf (U i) P θ = mgf (U 0) P θ := fun i =>
    by rw [mgf_congr_identDistrib (h.identDistrib i)]
  calc P {ω | 0 < ∑ i ∈ Finset.range m, U (a + i) ω}
      ≤ P {ω | 0 ≤ (∑ j ∈ s, U j) ω} := by
        apply measure_mono
        intro ω hω
        simp only [mem_setOf_eq] at hω ⊢
        rw [← hsum]; exact hω.le
    _ = ENNReal.ofReal (P.real {ω | 0 ≤ (∑ j ∈ s, U j) ω}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp (-θ * 0) * mgf (∑ j ∈ s, U j) P θ) := by
        apply ENNReal.ofReal_le_ofReal
        exact measure_ge_le_exp_mul_mgf 0 hθ.le
          (h.indep.integrable_exp_mul_sum h.measurable (fun i _ => hintU i))
    _ = ENNReal.ofReal (mgf (U 0) P θ ^ m) := by
        rw [mul_zero, Real.exp_zero, one_mul, h.indep.mgf_sum h.measurable s]
        simp only [s, Finset.prod_map, hmgf, Finset.prod_const, Finset.card_map, Finset.card_range]

/-- The chain started at `0` is nonnegative. -/
lemma chain_nonneg (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) : 0 ≤ chain U ω k := by
  cases k with
  | zero => simp [chain, lindley]
  | succ k => simp only [chain, lindley]; exact le_max_right _ _

lemma chain_succ (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) :
    chain U ω (k + 1) = max (chain U ω k + U k ω) 0 := rfl

/-- After a zero, as long as the chain stays positive it equals the partial sums. -/
lemma chain_run (U : ℕ → Ω → ℝ) (ω : Ω) {a : ℕ} (ha : chain U ω a = 0) :
    ∀ m : ℕ, (∀ j, 1 ≤ j → j ≤ m → 0 < chain U ω (a + j)) →
      chain U ω (a + m) = ∑ i ∈ Finset.range m, U (a + i) ω := by
  intro m
  induction m with
  | zero => intro _; simp [ha]
  | succ m ih =>
    intro hpos
    have ih' := ih (fun j h1 h2 => hpos j h1 (by omega))
    have hp := hpos (m + 1) (by omega) le_rfl
    rw [show a + (m + 1) = (a + m) + 1 by ring, chain_succ] at hp ⊢
    rw [Finset.sum_range_succ, ← ih']
    rcases le_total (chain U ω (a + m) + U (a + m) ω) 0 with hle | hle
    · rw [max_eq_right hle] at hp; exact absurd hp (lt_irrefl 0)
    · rw [max_eq_left hle]

end ReflectedRWLDP.SamplePath

end Sec_ChainProb

section Sec_Renewal

open Set Filter
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable (x : ℕ → ℝ)

lemma retTime_succ_le_iff (j k : ℕ) :
    retTime x (j + 1) ≤ (k : ℕ∞) ↔ ∃ m : ℕ, m ≤ k ∧ retTime x j < (m : ℕ∞) ∧ x m = 0 := by
  have hk : (k : ℕ∞) ≠ ⊤ := ENat.coe_ne_top k
  rw [← ENat.lt_add_one_iff hk]
  show (⨅ (m : ℕ) (_ : retTime x j < (m : ℕ∞)) (_ : x m = 0), (m : ℕ∞)) < (k : ℕ∞) + 1 ↔ _
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, ?_, h1, h2⟩
    have : (m : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast h3
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, h2, h3, ?_⟩
    have : (m : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le h1
    exact_mod_cast this

lemma retTime_succ_le_of_zero {j m : ℕ} (hjm : retTime x j < (m : ℕ∞)) (hm : x m = 0) :
    retTime x (j + 1) ≤ (m : ℕ∞) :=
  (retTime_succ_le_iff x j m).mpr ⟨m, le_rfl, hjm, hm⟩

lemma le_of_retTime_le : ∀ (j k : ℕ), retTime x j ≤ (k : ℕ∞) → j ≤ k
  | 0, _, _ => Nat.zero_le _
  | j + 1, k, h => by
    obtain ⟨m, hmk, hjm, -⟩ := (retTime_succ_le_iff x j k).mp h
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hjm
      · exact h0
    have hj : retTime x j ≤ ((m - 1 : ℕ) : ℕ∞) := by
      have : retTime x j < ((m - 1 + 1 : ℕ) : ℕ∞) := by rwa [Nat.sub_add_cancel hm1]
      exact (ENat.lt_add_one_iff (ENat.coe_ne_top _)).mp (by exact_mod_cast this)
    have := le_of_retTime_le j (m - 1) hj
    omega

lemma retTime_lt_of_succ_le {j k : ℕ} (h : retTime x (j + 1) ≤ (k : ℕ∞)) :
    retTime x j < (k : ℕ∞) := by
  obtain ⟨m, hmk, hjm, -⟩ := (retTime_succ_le_iff x j k).mp h
  exact lt_of_lt_of_le hjm (by exact_mod_cast hmk)

lemma Nset_bdd (k : ℕ) : BddAbove {j : ℕ | retTime x j ≤ (k : ℕ∞)} :=
  ⟨k, fun j hj => le_of_retTime_le x j k hj⟩

lemma Ncount_mem (k : ℕ) : retTime x (NcountNat x k) ≤ (k : ℕ∞) :=
  Nat.sSup_mem ⟨0, by simp [retTime]⟩ (Nset_bdd x k)

lemma Ncount_succ_not (k : ℕ) : ¬ retTime x (NcountNat x k + 1) ≤ (k : ℕ∞) := by
  intro h
  have := le_csSup (Nset_bdd x k) h
  unfold NcountNat at this
  omega

/-- The last return time up to `k`, as a natural number. -/
noncomputable def lastZero (k : ℕ) : ℕ := (retTime x (NcountNat x k)).toNat

lemma retTime_N_eq (k : ℕ) : retTime x (NcountNat x k) = (lastZero x k : ℕ∞) := by
  unfold lastZero
  rw [ENat.coe_toNat]
  exact ne_top_of_le_ne_top (ENat.coe_ne_top k) (Ncount_mem x k)

lemma lastZero_le (k : ℕ) : lastZero x k ≤ k := by
  have := Ncount_mem x k
  rw [retTime_N_eq] at this
  exact_mod_cast this

/-- A finite return time is a zero of the path (or `0`). -/
lemma zero_of_retTime (hx0 : x 0 = 0) : ∀ (j r : ℕ), retTime x j = (r : ℕ∞) → x r = 0
  | 0, r, h => by
    have : r = 0 := by simp [retTime] at h; exact_mod_cast h.symm
    rw [this, hx0]
  | j + 1, r, h => by
    obtain ⟨m, hmr, hjm, hm⟩ := (retTime_succ_le_iff x j r).mp (le_of_eq h)
    have h2 := retTime_succ_le_of_zero x hjm hm
    rw [h] at h2
    have : r = m := le_antisymm (by exact_mod_cast h2) hmr
    rw [this]; exact hm

lemma lastZero_zero (hx0 : x 0 = 0) (k : ℕ) : x (lastZero x k) = 0 :=
  zero_of_retTime x hx0 _ _ (retTime_N_eq x k)

lemma no_zero_after_lastZero (k : ℕ) {m : ℕ} (h1 : lastZero x k < m) (h2 : m ≤ k) : x m ≠ 0 := by
  intro hm
  apply Ncount_succ_not x k
  have := retTime_succ_le_of_zero x (j := NcountNat x k) (m := m)
    (by rw [retTime_N_eq]; exact_mod_cast h1) hm
  exact le_trans this (by exact_mod_cast h2)

lemma lastZero_eq_of_zero (hx0 : x 0 = 0) {k : ℕ} (hk : x k = 0) : lastZero x k = k := by
  rcases lt_or_eq_of_le (lastZero_le x k) with h | h
  · exact absurd hk (no_zero_after_lastZero x k h le_rfl)
  · exact h

lemma lastZero_mono (hx0 : x 0 = 0) {k k' : ℕ} (hkk : k ≤ k') : lastZero x k ≤ lastZero x k' := by
  by_contra hc
  push Not at hc
  exact no_zero_after_lastZero x k' hc (le_trans (lastZero_le x k) hkk) (lastZero_zero x hx0 k)

/-- Sum of the busy-period areas up to the `J`-th return. -/
lemma sum_W_eq (p : ℝ) : ∀ (J r : ℕ), retTime x J = (r : ℕ∞) →
    ∑ j ∈ Finset.Icc 1 J, W x p j = ∑ i ∈ Finset.Icc 1 r, ENNReal.ofReal (x i ^ p)
  | 0, r, h => by
    have : r = 0 := by simp [retTime] at h; exact_mod_cast h.symm
    subst this; simp
  | J + 1, r, h => by
    have hlt := retTime_lt_of_succ_le x (le_of_eq h)
    obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ, retTime x J = (r0 : ℕ∞) :=
      ⟨(retTime x J).toNat, (ENat.coe_toNat (ne_top_of_lt hlt)).symm⟩
    have hr0r : r0 < r := by rw [hr0] at hlt; exact_mod_cast hlt
    rw [Finset.sum_Icc_succ_top (by omega), sum_W_eq p J r0 hr0]
    have hW : W x p (J + 1) = ∑ i ∈ Finset.Ioc r0 r, ENNReal.ofReal (x i ^ p) := by
      unfold W
      rw [show J + 1 - 1 = J by omega, hr0, h]
      rw [tsum_eq_sum (s := Finset.Ioc r0 r)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [indicator_of_mem]
        simp only [mem_setOf_eq]
        exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      · intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [indicator_of_notMem]
        simp only [mem_setOf_eq, not_and]
        intro h1 h2
        exact hi ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [hW]
    have : Finset.Icc 1 r = Finset.Icc 1 r0 ∪ Finset.Ioc r0 r := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [this, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega

lemma sum_W_N (p : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j =
      ∑ i ∈ Finset.Icc 1 (lastZero x k), ENNReal.ofReal (x i ^ p) :=
  sum_W_eq x p _ _ (retTime_N_eq x k)

lemma sum_W_N_toReal (p : ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j).toReal =
      ∑ i ∈ Finset.Icc 1 (lastZero x k), x i ^ p := by
  rw [sum_W_N, ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (Real.rpow_nonneg (hx i) p)

lemma V_eq (p : ℝ) (n : ℕ) :
    V x p n = ∑ i ∈ Finset.Ioc (lastZero x n) n, x i ^ p := by
  classical
  unfold V
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, retTime_N_eq x n, Nat.cast_lt]
    omega
  · intro _ _; rfl

end ReflectedRWLDP.SamplePath

end Sec_Renewal

section Sec_Lemma38

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Step paths -/

lemma stepPath_apply (n : ℕ) (h : ℕ → ℝ) (t : ℝ) :
    (stepPath n h : ℝ → ℝ) t = h ⌊(n : ℝ) * clamp01 t⌋₊ := rfl

lemma clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_left ht.2, max_eq_right ht.1]

lemma floor_grid {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ⌊(n : ℝ) * clamp01 ((k : ℝ) / n)⌋₊ = k := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hmem : (k : ℝ) / n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hnpos]; exact_mod_cast hk⟩
  rw [clamp01_of_mem hmem, mul_div_cancel₀ _ hnpos.ne', Nat.floor_natCast]

lemma floor_le_n {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ⌊(n : ℝ) * clamp01 t⌋₊ ≤ n := by
  rw [clamp01_of_mem ht]
  apply Nat.floor_le_of_le
  calc (n:ℝ) * t ≤ n * 1 := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg n)
    _ = n := mul_one _

lemma stepPath_monotoneOn {n : ℕ} {h : ℕ → ℝ} (hmono : ∀ a b, a ≤ b → b ≤ n → h a ≤ h b) :
    MonotoneOn (stepPath n h : ℝ → ℝ) (Icc 0 1) := by
  intro s hs t ht hst
  rw [stepPath_apply, stepPath_apply]
  apply hmono _ _ _ (floor_le_n ht)
  apply Nat.floor_le_floor
  rw [clamp01_of_mem hs, clamp01_of_mem ht]
  exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)

/-! ### The deterministic estimate -/

variable {Ω : Type*} [MeasurableSpace Ω]

lemma sum_rpow_mono {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (p : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc 1 a, x i ^ p ≤ ∑ i ∈ Finset.Icc 1 b, x i ^ p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hab)
    (fun i _ _ => Real.rpow_nonneg (hx i) p)

/-- On the event that no excursion of the chain started at a zero in `[0,n]` stays positive for
`M` steps, the `M₁′` distance between `Ȳ_n` and `Z̄_n + S̄_n` is at most `2M/n`. -/
theorem dM1_Ybar_ZS_le (U : ℕ → Ω → ℝ) (p : ℝ) (ω : Ω) {n M : ℕ} (hn : 1 ≤ n)
    (hgood : ∀ a ≤ n, chain U ω a = 0 → ¬ ∀ j, 1 ≤ j → j ≤ M → 0 < chain U ω (a + j)) :
    dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω) ≤ ENNReal.ofReal (2 * ((M : ℝ) / n)) := by
  set x := chain U ω with hxdef
  have hx0 : x 0 = 0 := rfl
  have hxnn : ∀ i, 0 ≤ x i := chain_nonneg U ω
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set Yf : ℕ → ℝ := fun k => (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, x i ^ p with hYf
  set Zf : ℕ → ℝ := fun k =>
    (n : ℝ)⁻¹ * (∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j).toReal with hZf
  set Sf : ℕ → ℝ := fun k => if k = n then (n : ℝ)⁻¹ * V x p n else 0 with hSf
  have hZf' : ∀ k, Zf k = (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (lastZero x k), x i ^ p := by
    intro k; simp only [hZf]; rw [sum_W_N_toReal x p hxnn k]
  have hYn : Yf n = Zf n + Sf n := by
    simp only [hYf, hSf, if_pos rfl]
    rw [hZf', V_eq, ← mul_add]
    congr 1
    have : Finset.Icc 1 n = Finset.Icc 1 (lastZero x n) ∪ Finset.Ioc (lastZero x n) n := by
      ext i; have := lastZero_le x n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [this, Finset.sum_union]
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hagree : ∀ k ≤ n, (x k = 0 ∨ k = n) → Yf k = Zf k + Sf k := by
    intro k hk hk'
    rcases hk' with hz | rfl
    · by_cases hkn : k = n
      · subst hkn; exact hYn
      · simp only [hSf, if_neg hkn, add_zero]
        rw [hZf', lastZero_eq_of_zero x hx0 hz]
    · exact hYn
  -- the two paths
  set ξ := Ybar U p n ω
  set ζ := Zbar U p n ω + Sbar U p n ω
  have hξ : ∀ t, (ξ : ℝ → ℝ) t = Yf ⌊(n : ℝ) * clamp01 t⌋₊ := fun t => rfl
  have hζ : ∀ t, (ζ : ℝ → ℝ) t = Zf ⌊(n : ℝ) * clamp01 t⌋₊ + Sf ⌊(n : ℝ) * clamp01 t⌋₊ :=
    fun t => rfl
  have hYmono : ∀ a b, a ≤ b → b ≤ n → Yf a ≤ Yf b := by
    intro a b hab _
    simp only [hYf]
    exact mul_le_mul_of_nonneg_left (sum_rpow_mono hxnn p hab) (by positivity)
  have hWmono : ∀ a b, a ≤ b → b ≤ n → Zf a + Sf a ≤ Zf b + Sf b := by
    intro a b hab hbn
    rcases eq_or_lt_of_le hbn with hb | hb
    · rw [hb, ← hYn]
      rcases eq_or_lt_of_le (hb ▸ hab : a ≤ n) with ha | ha
      · rw [ha, ← hYn]
      · simp only [hSf, if_neg ha.ne, add_zero]
        rw [hZf']
        simp only [hYf]
        exact mul_le_mul_of_nonneg_left
          (sum_rpow_mono hxnn p (le_trans (lastZero_le x a) ha.le)) (by positivity)
    · simp only [hSf, if_neg (show a ≠ n by omega), if_neg hb.ne, add_zero]
      rw [hZf', hZf']
      exact mul_le_mul_of_nonneg_left (sum_rpow_mono hxnn p (lastZero_mono x hx0 hab))
        (by positivity)
  have hξm : MonotoneOn (ξ : ℝ → ℝ) (Icc 0 1) := stepPath_monotoneOn hYmono
  have hζm : MonotoneOn (ζ : ℝ → ℝ) (Icc 0 1) := by
    intro s hs t ht hst
    rw [hζ, hζ]
    apply hWmono _ _ _ (floor_le_n ht)
    apply Nat.floor_le_floor
    rw [clamp01_of_mem hs, clamp01_of_mem ht]
    exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)
  have hfl0 : ⌊(n : ℝ) * clamp01 0⌋₊ = 0 := by
    simp [clamp01]
  have hY0 : Yf 0 = 0 := by simp [hYf]
  have hW0 : Zf 0 + Sf 0 = 0 := by
    rw [hZf']
    have : lastZero x 0 = 0 := Nat.le_zero.mp (lastZero_le x 0)
    simp only [hSf, this, if_neg (show (0:ℕ) ≠ n by omega)]
    simp
  have h00 : (ξ : ℝ → ℝ) 0 = (ζ : ℝ → ℝ) 0 := by rw [hξ, hζ, hfl0, hY0, hW0]
  have hξ0 : 0 ≤ (ξ : ℝ → ℝ) 0 := by rw [hξ, hfl0, hY0]
  have hζ0 : 0 ≤ (ζ : ℝ → ℝ) 0 := by rw [hζ, hfl0, hW0]
  -- brackets
  have hbr : ∀ t ∈ Ioc (0:ℝ) 1, ∃ b ∈ Icc t 1, b ≤ t + (M : ℝ) / n ∧
      (ξ : ℝ → ℝ) b = (ζ : ℝ → ℝ) b := by
    intro t ht
    set c := ⌈(n : ℝ) * t⌉₊ with hc
    have hc1 : 1 ≤ c := by
      rw [hc, Nat.one_le_ceil_iff]; exact mul_pos hnpos ht.1
    have hcn : c ≤ n := by
      rw [hc, Nat.ceil_le]
      calc (n:ℝ) * t ≤ n * 1 := mul_le_mul_of_nonneg_left ht.2 hnpos.le
        _ = n := mul_one _
    have hcge : (n : ℝ) * t ≤ c := Nat.le_ceil _
    have hclt : (c : ℝ) < n * t + 1 := Nat.ceil_lt_add_one (mul_pos hnpos ht.1).le
    classical
    have hex : ∃ k, c ≤ k ∧ (x k = 0 ∨ k = n) := ⟨n, hcn, Or.inr rfl⟩
    set bi := Nat.find hex with hbi
    obtain ⟨hbic, hbiz⟩ := Nat.find_spec hex
    have hbin : bi ≤ n := Nat.find_min' hex ⟨hcn, Or.inr rfl⟩
    set a := lastZero x (c - 1)
    have ha : a ≤ c - 1 := lastZero_le x (c - 1)
    have hbiM : bi ≤ a + M := by
      by_contra hcon
      push Not at hcon
      apply hgood a (by omega) (lastZero_zero x hx0 _)
      intro j hj1 hjM
      rcases lt_or_eq_of_le (hxnn (a + j)) with hpos | hzero
      · exact hpos
      · exfalso
        by_cases hajc : a + j ≤ c - 1
        · exact no_zero_after_lastZero x (c - 1) (by omega) hajc hzero.symm
        · have hlt : a + j < bi := by omega
          exact Nat.find_min hex hlt ⟨by omega, Or.inl hzero.symm⟩
    refine ⟨(bi : ℝ) / n, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hnpos]
      have : (c : ℝ) ≤ bi := by exact_mod_cast hbic
      linarith
    · rw [div_le_one hnpos]; exact_mod_cast hbin
    · rw [div_le_iff₀ hnpos, add_mul, div_mul_cancel₀ _ hnpos.ne']
      have h1 : (bi : ℝ) ≤ a + M := by exact_mod_cast hbiM
      have h2 : (a : ℝ) ≤ c - 1 := by
        have : a + 1 ≤ c := by omega
        have : (a : ℝ) + 1 ≤ c := by exact_mod_cast this
        linarith
      linarith
    · rw [hξ, hζ, floor_grid hn hbin]
      exact hagree bi hbin hbiz
  have hM : 0 ≤ (M : ℝ) / n := by positivity
  exact dM1_le_of_grid ξ ζ one_pos hξm hζm hξ0 hζ0 hM h00 hbr

/-! ### Asymptotics -/

lemma log_bound_eventually {ρ δ α C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hα1 : α < 1) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (((n : ℝ) + 1) * ρ ^ ⌊(n : ℝ) * δ / 2⌋₊) ≤ C * (n : ℝ) ^ α := by
  set c := -Real.log ρ with hcdef
  have hc : 0 < c := by rw [hcdef, neg_pos]; exact Real.log_neg hρ0 hρ1
  set β := max α (1 / 2) with hβ
  have hβ1 : β < 1 := max_lt hα1 (by norm_num)
  set K := 4 + c + |C|
  have hK : 0 < K := by positivity
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (2 * K / (c * δ)), eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0:ℝ) < n := by linarith
  set M := ⌊(n : ℝ) * δ / 2⌋₊
  have hM : (n : ℝ) * δ / 2 - 1 < M := by
    have := Nat.lt_floor_add_one ((n : ℝ) * δ / 2); linarith
  have hlog : Real.log (((n : ℝ) + 1) * ρ ^ M) = Real.log ((n : ℝ) + 1) - c * M := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  -- `log (n+1) ≤ 4 n^β`
  have hnβ : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hn1' (le_max_right _ _)
  have hnα : (n : ℝ) ^ α ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hn1' (le_max_left _ _)
  have hβge : (1:ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1' (by positivity)
  have hl1 : Real.log ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ β := by
    have h1 := Real.log_le_rpow_div (x := (n : ℝ) + 1) (by positivity)
      (by norm_num : (0:ℝ) < 1 / 2)
    have h2 : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (4 * n) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h3 : (4 * (n : ℝ)) ^ (1 / 2 : ℝ) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hnpos.le]
      congr 1
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    have : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by ring
    linarith
  have hsplit : c * δ / 2 * (n : ℝ) = c * δ / 2 * ((n : ℝ) ^ (1 - β) * (n : ℝ) ^ β) := by
    rw [← Real.rpow_add hnpos]; simp
  have hbig : K * (n : ℝ) ^ β ≤ c * δ / 2 * n := by
    have h1 : 2 * K / (c * δ) * (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 - β) * (n : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    rw [hsplit]
    have h2 : K * (n : ℝ) ^ β = c * δ / 2 * (2 * K / (c * δ) * (n : ℝ) ^ β) := by
      field_simp
    rw [h2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hCα : -(|C| * (n : ℝ) ^ α) ≤ C * (n : ℝ) ^ α := by
    have := neg_abs_le C
    nlinarith [Real.rpow_nonneg hnpos.le α]
  rw [hlog]
  have hcM : c * ((n : ℝ) * δ / 2 - 1) ≤ c * M := mul_le_mul_of_nonneg_left hM.le hc.le
  nlinarith [abs_nonneg C]

lemma speedLog_le_of_le {s q : ℝ} {Q : ℝ≥0∞} (hs : 0 < s) (hq : 0 < q) (hQ : Q ≤ ENNReal.ofReal q)
    {C : ℝ} (hC : Real.log q ≤ C * s) : speedLog s Q ≤ (C : EReal) := by
  unfold speedLog
  calc ((s⁻¹ : ℝ) : EReal) * ENNReal.log Q ≤ ((s⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal q) :=
        mul_le_mul_of_nonneg_left (ENNReal.log_le_log hQ) (by exact_mod_cast (inv_pos.mpr hs).le)
    _ = ((s⁻¹ * Real.log q : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal_of_pos hq, EReal.coe_mul]
    _ ≤ (C : EReal) := by
        apply EReal.coe_le_coe_iff.mpr
        rw [inv_mul_le_iff₀ hs]; linarith

/-- **Lemma 3.8.** `Ȳ_n` and `Z̄_n + S̄_n` are exponentially equivalent at speed `n^α`. -/
theorem lemma_3_8' {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ExpEquivalent P (Ybar U p) (fun n ω => Zbar U p n ω + Sbar U p n ω) dM1
      (fun n => (n : ℝ) ^ alpha p) := by
  intro δ hδ
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_rho h
  have hα0 : 0 < alpha p := by unfold alpha; have := h.p_pos; positivity
  have hα1 : alpha p < 1 := by
    unfold alpha; have := h.p_pos; rw [div_lt_one (by linarith)]; linarith
  -- the probability bound
  have hprob : ∀ n : ℕ, 1 ≤ n → 1 ≤ ⌊(n : ℝ) * δ / 2⌋₊ →
      P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)} ≤
        ENNReal.ofReal (((n : ℝ) + 1) * ρ ^ ⌊(n : ℝ) * δ / 2⌋₊) := by
    intro n hn hM
    set M := ⌊(n : ℝ) * δ / 2⌋₊
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    have h2M : 2 * ((M : ℝ) / n) ≤ δ := by
      have : (M : ℝ) ≤ n * δ / 2 := Nat.floor_le (by positivity)
      rw [mul_div_assoc', div_le_iff₀ hnpos]; linarith
    have hsub : {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)} ⊆
        ⋃ a ∈ Finset.range (n + 1), {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω} := by
      intro ω hω
      simp only [mem_setOf_eq] at hω
      by_contra hcon
      simp only [mem_iUnion, mem_setOf_eq, Finset.mem_range, not_exists, not_lt] at hcon
      have hgood : ∀ a ≤ n, chain U ω a = 0 →
          ¬ ∀ j, 1 ≤ j → j ≤ M → 0 < chain U ω (a + j) := by
        intro a ha hza hrun
        have := chain_run U ω hza M hrun
        have hpos := hrun M hM le_rfl
        rw [this] at hpos
        exact absurd (hcon a (by omega)) (not_le.mpr hpos)
      have := dM1_Ybar_ZS_le U p ω hn hgood
      exact absurd (lt_of_lt_of_le hω (le_trans this (ENNReal.ofReal_le_ofReal h2M)))
        (lt_irrefl _)
    calc P _ ≤ P (⋃ a ∈ Finset.range (n + 1), {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω}) :=
          measure_mono hsub
      _ ≤ ∑ a ∈ Finset.range (n + 1), P {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ a ∈ Finset.range (n + 1), ENNReal.ofReal (ρ ^ M) :=
          Finset.sum_le_sum fun a _ => hρ a M
      _ = ENNReal.ofReal (((n : ℝ) + 1) * ρ ^ M) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [ENNReal.ofReal_add (by positivity) zero_le_one]
          simp
  -- conclusion
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  have hev : ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)}) ≤
        ((y - 1 : ℝ) : EReal) := by
    have hMlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊(n : ℝ) * δ / 2⌋₊ := by
      have : Tendsto (fun n : ℕ => ⌊(n : ℝ) * δ / 2⌋₊) atTop atTop := by
        apply tendsto_nat_floor_atTop.comp
        exact (tendsto_natCast_atTop_atTop.atTop_mul_const hδ).atTop_div_const (by norm_num)
      exact this.eventually_ge_atTop 1
    filter_upwards [log_bound_eventually (C := y - 1) hρ0 hρ1 hδ hα1, hMlarge,
      eventually_ge_atTop 1] with n hlog hM hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    exact speedLog_le_of_le (Real.rpow_pos_of_pos hnpos _) (by positivity) (hprob n hn hM) hlog
  calc limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)})) atTop
      ≤ ((y - 1 : ℝ) : EReal) := limsup_le_of_le (by isBoundedDefault) hev
    _ < (y : EReal) := by exact_mod_cast (show y - 1 < y by linarith)

end ReflectedRWLDP.SamplePath

end Sec_Lemma38

open MeasureTheory ReflectedRWLDP.SamplePath in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) :
    ExpEquivalent P (Ybar U p) (fun n ω => Zbar U p n ω + Sbar U p n ω) dM1
      (fun n => (n : ℝ) ^ alpha p) :=
  ReflectedRWLDP.SamplePath.lemma_3_8' h
