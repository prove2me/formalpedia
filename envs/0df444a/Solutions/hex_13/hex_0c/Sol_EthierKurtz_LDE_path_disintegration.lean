-- Prove2me | solution 1 for EthierKurtz.LDE_path_disintegration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:54:57.612913+00:00
-- url     : https://prove2.me/submissions/3e4cbb13-581d-48fd-888b-4abaa9a51fac

import Mathlib

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.LDEdis

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "CP" => {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}

/-- time attached to an index -/
noncomputable def tm (a : ℕ × ℕ) : ℝ≥0 := (a.1 : ℝ≥0) / ((a.2 : ℝ≥0) + 1)

/-- approximating index of a time -/
noncomputable def ix (t : ℝ≥0) (n : ℕ) : ℕ × ℕ := (⌈(t : ℝ) * ((n : ℝ) + 1)⌉₊, n)

lemma tm_ix_ge (t : ℝ≥0) (n : ℕ) : t ≤ tm (ix t n) := by
  rw [← NNReal.coe_le_coe]
  simp only [tm, ix, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  rw [le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma tm_ix_le (t : ℝ≥0) (n : ℕ) : (tm (ix t n) : ℝ) ≤ t + 1 / ((n : ℝ) + 1) := by
  simp only [tm, ix, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  rw [div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
  have := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ((n : ℝ) + 1) by positivity)
  linarith

lemma tendsto_tm_ix (t : ℝ≥0) : Tendsto (fun n => tm (ix t n)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have h1 : Tendsto (fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun n => NNReal.coe_le_coe.2 (tm_ix_ge t n)) (fun n => tm_ix_le t n)

lemma dist_tm_ix_le (t : ℝ≥0) (n : ℕ) : dist (tm (ix t n)) t ≤ 1 / ((n : ℝ) + 1) := by
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (tm_ix_ge t n)))]
  linarith [tm_ix_le t n]

/-- locally uniformly continuous skeletons -/
def G : Set (ℕ × ℕ → E) :=
  {σ | ∀ m k : ℕ, ∃ j : ℕ, ∀ a b : ℕ × ℕ, tm a ≤ m → tm b ≤ m →
    dist (tm a) (tm b) < 1 / ((j : ℝ) + 1) → dist (σ a) (σ b) ≤ 1 / ((k : ℝ) + 1)}

lemma measurableSet_G : MeasurableSet (G (d := d)) := by
  have : (G (d := d)) = ⋂ m : ℕ, ⋂ k : ℕ, ⋃ j : ℕ, ⋂ a : ℕ × ℕ, ⋂ b : ℕ × ℕ,
      {σ : ℕ × ℕ → E | tm a ≤ m → tm b ≤ m →
        dist (tm a) (tm b) < 1 / ((j : ℝ) + 1) → dist (σ a) (σ b) ≤ 1 / ((k : ℝ) + 1)} := by
    ext σ; simp [G]
  rw [this]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun k => MeasurableSet.iUnion
    fun j => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  by_cases h : tm a ≤ m ∧ tm b ≤ m ∧ dist (tm a) (tm b) < 1 / ((j : ℝ) + 1)
  · have : {σ : ℕ × ℕ → E | tm a ≤ m → tm b ≤ m →
        dist (tm a) (tm b) < 1 / ((j : ℝ) + 1) → dist (σ a) (σ b) ≤ 1 / ((k : ℝ) + 1)} =
        {σ | dist (σ a) (σ b) ≤ 1 / ((k : ℝ) + 1)} := by
      ext σ; exact ⟨fun H => H h.1 h.2.1 h.2.2, fun H _ _ _ => H⟩
    rw [this]
    exact measurableSet_le ((measurable_pi_apply a).dist (measurable_pi_apply b)) measurable_const
  · have : {σ : ℕ × ℕ → E | tm a ≤ m → tm b ≤ m →
        dist (tm a) (tm b) < 1 / ((j : ℝ) + 1) → dist (σ a) (σ b) ≤ 1 / ((k : ℝ) + 1)} =
        Set.univ := by
      ext σ; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ h
    rw [this]; exact MeasurableSet.univ

lemma cauchy_of_G {σ : ℕ × ℕ → E} (hσ : σ ∈ G) (t : ℝ≥0) :
    CauchySeq (fun n => σ (ix t n)) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨j, hj⟩ := hσ (⌈(t : ℝ)⌉₊ + 1) k
  refine ⟨2 * j + 3, fun n hn => ?_⟩
  have hb : ∀ n, tm (ix t n) ≤ ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0) := by
    intro n
    rw [← NNReal.coe_le_coe]
    have := tm_ix_le t n
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 := Nat.le_ceil (t : ℝ)
    push_cast; linarith
  refine lt_of_le_of_lt (hj _ _ (hb n) (hb (2 * j + 3)) ?_) hk
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hn' : (2 * (j : ℝ) + 4) ≤ (n : ℝ) + 1 := by
    have : ((2 * j + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  have e1 : 1 / ((n : ℝ) + 1) ≤ 1 / (2 * (j : ℝ) + 4) :=
    one_div_le_one_div_of_le (by positivity) hn'
  have e2 : 1 / (((2 * j + 3 : ℕ) : ℝ) + 1) = 1 / (2 * (j : ℝ) + 4) := by push_cast; ring_nf
  have e3 : 1 / (2 * (j : ℝ) + 4) + 1 / (2 * (j : ℝ) + 4) < 1 / ((j : ℝ) + 1) := by
    rw [← add_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc dist (tm (ix t n)) (tm (ix t (2 * j + 3)))
      ≤ dist (tm (ix t n)) t + dist (tm (ix t (2 * j + 3))) t := dist_triangle_right _ _ _
    _ ≤ 1 / ((n : ℝ) + 1) + 1 / (((2 * j + 3 : ℕ) : ℝ) + 1) :=
        add_le_add (dist_tm_ix_le t n) (dist_tm_ix_le t (2 * j + 3))
    _ < 1 / ((j : ℝ) + 1) := by rw [e2]; linarith

open Classical in
/-- continuous extension of a skeleton (junk outside `G`) -/
noncomputable def extf (σ : ℕ × ℕ → E) (t : ℝ≥0) : E :=
  if σ ∈ G then limUnder atTop (fun n => σ (ix t n)) else 0

lemma tendsto_extf {σ : ℕ × ℕ → E} (hσ : σ ∈ G) (t : ℝ≥0) :
    Tendsto (fun n => σ (ix t n)) atTop (𝓝 (extf σ t)) := by
  simp only [extf, hσ, if_true]
  exact (cauchy_of_G hσ t).tendsto_limUnder

lemma extf_unif {σ : ℕ × ℕ → E} (hσ : σ ∈ G) (m k : ℕ) : ∃ j : ℕ, ∀ t t' : ℝ≥0, t < m → t' < m →
    dist t t' < 1 / ((j : ℝ) + 1) → dist (extf σ t) (extf σ t') ≤ 1 / ((k : ℝ) + 1) := by
  obtain ⟨j, hj⟩ := hσ m k
  refine ⟨j, fun t t' ht ht' htt' => ?_⟩
  have h1 := (tendsto_extf hσ t).dist (tendsto_extf hσ t')
  refine le_of_tendsto h1 ?_
  have ha := tendsto_tm_ix t
  have hb := tendsto_tm_ix t'
  have e1 : ∀ᶠ n in atTop, tm (ix t n) < m := ha.eventually (gt_mem_nhds ht)
  have e2 : ∀ᶠ n in atTop, tm (ix t' n) < m := hb.eventually (gt_mem_nhds ht')
  have e3 : ∀ᶠ n in atTop, dist (tm (ix t n)) (tm (ix t' n)) < 1 / ((j : ℝ) + 1) :=
    (ha.dist hb).eventually (gt_mem_nhds htt')
  filter_upwards [e1, e2, e3] with n h1 h2 h3
  exact hj _ _ h1.le h2.le h3

lemma continuous_extf (σ : ℕ × ℕ → E) : Continuous (extf σ) := by
  by_cases hσ : σ ∈ G
  · rw [Metric.continuous_iff]
    intro t ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, hj⟩ := extf_unif hσ (⌈(t : ℝ)⌉₊ + 1) k
    refine ⟨min (1 / ((j : ℝ) + 1)) 1, by positivity, fun t' ht' => ?_⟩
    have htm : t < ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe]; push_cast; linarith [Nat.le_ceil (t : ℝ)]
    have ht'm : t' < ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe]; push_cast
      have := lt_of_lt_of_le ht' (min_le_right _ _)
      rw [NNReal.dist_eq] at this
      have := (abs_lt.1 this).2
      linarith [Nat.le_ceil (t : ℝ)]
    rw [dist_comm]
    exact lt_of_le_of_lt (hj t t' htm ht'm (by
      rw [dist_comm]; exact lt_of_lt_of_le ht' (min_le_left _ _))) hk
  · have : extf σ = fun _ => 0 := by funext t; simp [extf, hσ]
    rw [this]; exact continuous_const

/-- the extension map into continuous paths -/
noncomputable def ext (σ : ℕ × ℕ → E) : CP := ⟨extf σ, continuous_extf σ⟩

/-- restriction to the skeleton -/
noncomputable def res (w : CP) : ℕ × ℕ → E := fun a => w.val (tm a)

lemma measurable_res : Measurable (res (d := d)) :=
  measurable_pi_lambda _ fun a => (measurable_pi_apply (tm a)).comp measurable_subtype_coe

lemma measurable_ext : Measurable (ext (d := d)) := by
  refine Measurable.subtype_mk (measurable_pi_lambda _ fun t => ?_)
  classical
  have hlim : Tendsto (fun n (σ : ℕ × ℕ → E) => if σ ∈ G then σ (ix t n) else 0) atTop
      (𝓝 (fun σ => extf σ t)) := by
    rw [tendsto_pi_nhds]; intro σ
    by_cases hσ : σ ∈ G
    · simp only [hσ, if_true]; exact tendsto_extf hσ t
    · simp only [hσ, if_false, extf]; exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable (fun n =>
    Measurable.piecewise measurableSet_G (measurable_pi_apply _) measurable_const) hlim

lemma res_mem_G (w : CP) : res w ∈ G := by
  intro m k
  have hc : UniformContinuousOn w.val (Set.Icc 0 (m : ℝ≥0)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous w.2.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  refine ⟨j, fun a b ha hb hab => ?_⟩
  exact (hδ' (tm a) ⟨bot_le, ha⟩ (tm b) ⟨bot_le, hb⟩ (hab.trans hj)).le

lemma ext_res (w : CP) : ext (res w) = w := by
  apply Subtype.ext
  funext t
  have h1 := tendsto_extf (res_mem_G w) t
  have h2 : Tendsto (fun n => res w (ix t n)) atTop (𝓝 (w.val t)) :=
    (w.2.tendsto t).comp (tendsto_tm_ix t)
  exact tendsto_nhds_unique h1 h2

theorem path_disintegration
    (L : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) [IsProbabilityMeasure L] :
    ∃ κ : Kernel (EuclideanSpace ℝ (Fin d)) {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x},
      IsMarkovKernel κ ∧
      (L.map (fun w => w.val 0)) ⊗ₘ κ = L.map (fun w => (w.val 0, w)) := by
  have h0 : Measurable (fun w : CP => w.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  let κS := condDistrib (res (d := d)) (fun w : CP => w.val 0) L
  refine ⟨κS.map ext, Kernel.IsMarkovKernel.map _ measurable_ext, ?_⟩
  rw [Measure.compProd_map measurable_ext,
    compProd_map_condDistrib measurable_res.aemeasurable,
    Measure.map_map (measurable_id.prodMap measurable_ext) (h0.prodMk measurable_res)]
  congr 1
  funext w
  simp [ext_res]

end EthierKurtz.LDEdis

open EthierKurtz in
theorem solution {d : ℕ}
    (L : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) [IsProbabilityMeasure L] :
    ∃ κ : Kernel (EuclideanSpace ℝ (Fin d)) {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x},
      IsMarkovKernel κ ∧
      (L.map (fun w => w.val 0)) ⊗ₘ κ = L.map (fun w => (w.val 0, w)) := by
  exact EthierKurtz.LDEdis.path_disintegration L
