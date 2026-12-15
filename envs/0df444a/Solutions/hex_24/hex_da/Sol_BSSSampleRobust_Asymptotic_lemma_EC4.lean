-- Prove2me | solution 1 for BSSSampleRobust.Asymptotic.lemma_EC4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:51:57.050647+00:00
-- url     : https://prove2.me/submissions/d276da44-4f01-4f31-b81c-3ddb2740c79f

import Mathlib
import Definitions.hex_ff.hex_52.Def_BSSSampleRobust_Asymptotic_Sampling

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BSSSampleRobust.Asymptotic.EC4Aux
open BSSSampleRobust.Asymptotic

lemma lint_completion {E : Type*} [MeasurableSpace E] (Q : Measure E) {F : E → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ x : NullMeasurableSpace E Q, F x ∂Q.completion = ∫⁻ x, F x ∂Q := by
  let i : NullMeasurableSpace E Q → E := fun x => x
  have hid : Measurable i := by
    intro s hs; exact hs.nullMeasurableSet
  have hmap : Q.completion.map i = Q := by
    ext s hs
    rw [Measure.map_apply hid hs]; exact Measure.completion_apply Q s
  conv_rhs => rw [← hmap]
  rw [lintegral_map hF hid]

lemma toENNReal_real (r : ℝ) : ((r : EReal)).toENNReal = ENNReal.ofReal r := by
  rcases le_or_gt r 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h]; exact EReal.toENNReal_of_nonpos (by exact_mod_cast h)
  · simp [EReal.toENNReal, ENNReal.ofReal]

lemma expect_integrable {E : Type*} [MeasurableSpace E] (Q : Measure E) {g : E → ℝ}
    (hg : Integrable g Q) (hgm : Measurable g) :
    expectation Q (fun z => (g z : EReal)) = ((∫ z, g z ∂Q : ℝ) : EReal) := by
  unfold expectation DupacovaWets.Consistency.expect
  simp only [toENNReal_real, ← EReal.coe_neg]
  erw [lint_completion Q (F := fun z => ENNReal.ofReal (g z)) (by fun_prop),
    lint_completion Q (F := fun z => ENNReal.ofReal (-g z)) (by fun_prop)]
  have h1 : ∫⁻ z, ENNReal.ofReal (g z) ∂Q ≠ ∞ := (hg.lintegral_lt_top).ne
  have h2 : ∫⁻ z, ENNReal.ofReal (-g z) ∂Q ≠ ∞ := (hg.neg.lintegral_lt_top).ne
  rw [if_neg h1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  rw [← EReal.coe_ennreal_toReal h1, ← EReal.coe_ennreal_toReal h2]
  rfl


lemma ae_of_concentrated {E : Type*} [MeasurableSpace E] {Z : Set E} {Q : Measure E}
    (hQ : concentrated Z Q) : ∀ᵐ z ∂Q, z ∈ Z := by
  obtain ⟨hP, h1⟩ := hQ
  unfold expectation DupacovaWets.Consistency.expect at h1
  have hneg : ∀ z : NullMeasurableSpace E Q,
      (-(truncated Z (fun _ => (1:ℝ)) z)).toENNReal = 0 := by
    intro z; unfold truncated; split_ifs
    · exact EReal.toENNReal_of_nonpos (by norm_num)
    · simp
  have h0 : ∫⁻ ξ : NullMeasurableSpace E Q, (-truncated Z (fun _ => (1:ℝ)) ξ).toENNReal
      ∂Q.completion = 0 := by simp only [hneg, lintegral_zero]
  rw [h0, EReal.coe_ennreal_zero, sub_zero] at h1
  split_ifs at h1 with hI
  · exact absurd h1 (not_eq_of_beq_eq_false rfl)
  have hL : ∫⁻ z : NullMeasurableSpace E Q, (truncated Z (fun _ => (1:ℝ)) z).toENNReal
      ∂Q.completion = 1 := by exact_mod_cast h1
  obtain ⟨g, hgm, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq (μ := Q.completion)
    (fun z : NullMeasurableSpace E Q => (truncated Z (fun _ => (1:ℝ)) z).toENNReal)
  have hg1 : ∀ z, g z ≤ 1 := by
    intro z; refine (hgle z).trans ?_
    show (truncated Z (fun _ => (1:ℝ)) z).toENNReal ≤ 1
    unfold truncated; split_ifs
    · rw [toENNReal_real]; simp
    · simp
  have hgZ : ∀ z, z ∉ Z → g z = 0 := by
    intro z hz; have h := hgle z
    change g z ≤ (truncated Z (fun _ => (1:ℝ)) z).toENNReal at h
    unfold truncated at h; rw [if_neg hz] at h; simpa using h
  have : IsProbabilityMeasure Q.completion := ⟨by
    rw [show (Set.univ : Set (NullMeasurableSpace E Q)) = (Set.univ : Set E) from rfl]
    exact (Measure.completion_apply Q _).trans measure_univ⟩
  have hint : ∫⁻ z, (1 - g z) ∂Q.completion = 0 := by
    rw [lintegral_sub hgm (by rw [← hgeq, hL]; simp) (Filter.Eventually.of_forall hg1)]
    simp [← hgeq, hL]
  rw [lintegral_eq_zero_iff (by fun_prop)] at hint
  have : ∀ᵐ z ∂Q.completion, z ∈ Z := by
    filter_upwards [hint] with z hz
    by_contra hzZ
    have h0 := hgZ z hzZ
    have hz' : 1 - g z = 0 := hz
    rw [h0] at hz'; simp at hz'
  exact this

lemma int_of_expect_le {E : Type*} [MeasurableSpace E] (Q : Measure E) {u : E → ℝ}
    (hu : Measurable u) (hu0 : ∀ z, 0 ≤ u z) {θ : ℝ}
    (h : expectation Q (fun z => (u z : EReal)) ≤ (θ : EReal)) :
    Integrable u Q ∧ ∫ z, u z ∂Q ≤ θ := by
  have hfin : ∫⁻ z, ENNReal.ofReal (u z) ∂Q ≠ ∞ := by
    intro hI
    unfold expectation DupacovaWets.Consistency.expect at h
    simp only [toENNReal_real] at h
    erw [lint_completion Q (F := fun z => ENNReal.ofReal (u z)) (by fun_prop)] at h
    rw [if_pos hI] at h
    exact absurd h (by simp)
  have hI : Integrable u Q := by
    refine ⟨hu.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : ∀ z, ‖u z‖ₑ = ENNReal.ofReal (u z) := by
      intro z; rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hu0 z)]
    simp_rw [this]; exact lt_top_iff_ne_top.2 hfin
  refine ⟨hI, ?_⟩
  rw [expect_integrable Q hI hu] at h
  exact_mod_cast h



abbrev V (p : ℝ≥0∞) (d : ℕ) := Vec p (Fin d)

lemma get_coupling {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ} {Q ν : Measure (V p d)} {θ : ℝ}
    (hW : WassersteinDRO.Duality.wassersteinDistance 1 Q ν ≤ ENNReal.ofReal θ) (hθ : 0 ≤ θ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ π : Measure (V p d × V p d), π.map Prod.fst = Q ∧ π.map Prod.snd = ν ∧
      ∫⁻ x, ENNReal.ofReal ‖x.1 - x.2‖ ∂π < ENNReal.ofReal (θ + δ) := by
  unfold WassersteinDRO.Duality.wassersteinDistance at hW
  rw [div_one, ENNReal.rpow_one] at hW
  have hlt : ENNReal.ofReal θ < ENNReal.ofReal (θ + δ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  obtain ⟨π, hπ⟩ := iInf_lt_iff.1 (hW.trans_lt hlt)
  obtain ⟨hc, hπ'⟩ := iInf_lt_iff.1 hπ
  refine ⟨π, hc.1, hc.2, ?_⟩
  simpa [Real.rpow_one] using hπ'

lemma emp_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N : ℕ} (data : Fin N → V p d) :
    ∀ᵐ y ∂(WassersteinDRO.Duality.empiricalDistribution data), y ∈ Set.range data := by
  unfold WassersteinDRO.Duality.empiricalDistribution
  rw [ae_iff]
  have hm : MeasurableSet {a | a ∉ Set.range data} :=
    (Set.finite_range data).measurableSet.compl
  rw [Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply]
  simp [Measure.dirac_apply' _ hm]

lemma integral_emp {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N : ℕ} (data : Fin N → V p d)
    (g : V p d → ℝ) :
    ∫ y, g y ∂(WassersteinDRO.Duality.empiricalDistribution data) =
      (N : ℝ)⁻¹ * ∑ j, g (data j) := by
  unfold WassersteinDRO.Duality.empiricalDistribution
  rw [integral_smul_measure, integral_finset_sum_measure]
  · simp [integral_dirac, smul_eq_mul]
  · intro j _; exact (integrable_dirac (by simp))


lemma core {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N : ℕ} (hN : 1 ≤ N) (data : Fin N → V p d)
    (Q : Measure (V p d)) [IsProbabilityMeasure Q]
    (f : V p d → ℝ) (hf : Measurable f) (Z' : Set (V p d)) (hZ' : ∀ᵐ x ∂Q, x ∈ Z')
    (B : ℝ) (hB : ∀ x ∈ Z', |f x| ≤ B) (σ : V p d → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hbd : ∀ x ∈ Z', ∀ j, f x ≤ σ (data j) + k * ‖x - data j‖)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 < δ)
    (hW : WassersteinDRO.Duality.wassersteinDistance 1 Q
      (WassersteinDRO.Duality.empiricalDistribution data) ≤ ENNReal.ofReal θ) :
    Integrable f Q ∧ ∫ x, f x ∂Q ≤ (N : ℝ)⁻¹ * ∑ j, σ (data j) + k * (θ + δ) := by
  have hfi : Integrable f Q := by
    refine Integrable.of_bound hf.aestronglyMeasurable B ?_
    filter_upwards [hZ'] with z hz
    rw [Real.norm_eq_abs]; exact hB z hz
  refine ⟨hfi, ?_⟩
  obtain ⟨π, hc1, hc2, hcost⟩ := get_coupling hW hθ hδ
  set ν := WassersteinDRO.Duality.empiricalDistribution data with hν
  have hπfin : IsFiniteMeasure π := by
    constructor
    have : π Set.univ = (π.map Prod.fst) Set.univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
    rw [this, hc1]; simp
  set S := Finset.univ.image data with hS
  set σ' : V p d → ℝ := fun y => ∑ v ∈ S, Set.indicator {v} (fun _ => σ v) y with hσ'
  have hσ'm : Measurable σ' := by
    refine Finset.measurable_sum _ fun v _ => ?_
    exact (measurable_const.indicator (measurableSet_singleton v))
  have hσ'eq : ∀ j, σ' (data j) = σ (data j) := by
    intro j
    simp only [hσ', Set.indicator_apply, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq]
    simp [hS]
  have hZπ : ∀ᵐ x ∂π, x.1 ∈ Z' := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [hc1]; exact hZ'
  have hDπ : ∀ᵐ x ∂π, x.2 ∈ Set.range data := by
    refine ae_of_ae_map measurable_snd.aemeasurable ?_
    rw [hc2]; exact emp_ae data
  have hf1 : Integrable (fun x : V p d × V p d => f x.1) π := by
    have : Integrable f (π.map Prod.fst) := by rw [hc1]; exact hfi
    exact (integrable_map_measure hf.aestronglyMeasurable
      measurable_fst.aemeasurable).1 this
  have hνi : Integrable σ' ν := by
    rw [hν]; unfold WassersteinDRO.Duality.empiricalDistribution
    refine Integrable.smul_measure ?_ (by simp; omega)
    refine integrable_finset_sum_measure.2 fun j _ => ?_
    exact integrable_dirac (by simp)
  have hσ2 : Integrable (fun x : V p d × V p d => σ' x.2) π := by
    have : Integrable σ' (π.map Prod.snd) := by rw [hc2]; exact hνi
    exact (integrable_map_measure hσ'm.aestronglyMeasurable
      measurable_snd.aemeasurable).1 this
  have hnm : Measurable (fun x : V p d × V p d => ‖x.1 - x.2‖) := by fun_prop
  have hcfin : ∫⁻ x, ENNReal.ofReal ‖x.1 - x.2‖ ∂π ≠ ∞ := ne_top_of_lt (hcost.trans ENNReal.ofReal_lt_top)
  have hni : Integrable (fun x : V p d × V p d => ‖x.1 - x.2‖) π := by
    refine ⟨hnm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : ∀ x : V p d × V p d, ‖‖x.1 - x.2‖‖ₑ = ENNReal.ofReal ‖x.1 - x.2‖ := by
      intro x; rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
    simp_rw [this]; exact lt_top_iff_ne_top.2 hcfin
  have hnint : ∫ x, ‖x.1 - x.2‖ ∂π ≤ θ + δ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => norm_nonneg _)
      hnm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hcost.le
  have hQf : ∫ x, f x ∂Q = ∫ x, f x.1 ∂π := by
    rw [← hc1, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  have hσint : ∫ x, σ' x.2 ∂π = (N : ℝ)⁻¹ * ∑ j, σ (data j) := by
    rw [← integral_map measurable_snd.aemeasurable hσ'm.aestronglyMeasurable, hc2, hν,
      integral_emp]
    simp_rw [hσ'eq]
  rw [hQf]
  calc ∫ x, f x.1 ∂π ≤ ∫ x, (σ' x.2 + k * ‖x.1 - x.2‖) ∂π := by
        refine integral_mono_ae hf1 (hσ2.add (hni.const_mul k)) ?_
        filter_upwards [hZπ, hDπ] with x hx1 hx2
        obtain ⟨j, hj⟩ := hx2
        show f x.1 ≤ σ' x.2 + k * ‖x.1 - x.2‖
        rw [← hj, hσ'eq]
        exact hbd x.1 hx1 j
    _ = ∫ x, σ' x.2 ∂π + k * ∫ x, ‖x.1 - x.2‖ ∂π := by
        rw [integral_add hσ2 (hni.const_mul k), integral_const_mul]
    _ ≤ (N : ℝ)⁻¹ * ∑ j, σ (data j) + k * (θ + δ) := by
        rw [hσint]; gcongr


lemma ae_range_of_W0 {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N : ℕ} (hN : 1 ≤ N) (data : Fin N → V p d)
    (Q : Measure (V p d)) [IsProbabilityMeasure Q]
    (hW : WassersteinDRO.Duality.wassersteinDistance 1 Q
      (WassersteinDRO.Duality.empiricalDistribution data) ≤ ENNReal.ofReal 0) :
    ∀ᵐ x ∂Q, x ∈ Set.range data := by
  set D := Set.range data with hD
  have hDc : IsClosed D := (Set.finite_range data).isClosed
  have hDne : D.Nonempty := ⟨data ⟨0, by omega⟩, ⟨_, rfl⟩⟩
  set U : ℕ → Set (V p d) := fun n => {x | (1 / ((n : ℝ) + 1)) ≤ Metric.infDist x D} with hU
  have hUm : ∀ n, MeasurableSet (U n) := fun n =>
    measurableSet_le measurable_const (Metric.continuous_infDist_pt D).measurable
  have hU0 : ∀ n, Q (U n) = 0 := by
    intro n
    set c : ℝ := 1 / ((n : ℝ) + 1) with hc
    have hcpos : 0 < c := by positivity
    have key : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal c * Q (U n) ≤ ENNReal.ofReal δ := by
      intro δ hδ
      obtain ⟨π, hc1, hc2, hcost⟩ := get_coupling hW le_rfl hδ
      rw [zero_add] at hcost
      have hDπ : ∀ᵐ x ∂π, x.2 ∈ D := by
        refine ae_of_ae_map measurable_snd.aemeasurable ?_
        rw [hc2]; exact emp_ae data
      have hT : MeasurableSet (Prod.fst ⁻¹' U n : Set (V p d × V p d)) := measurable_fst (hUm n)
      have hQU : Q (U n) = π (Prod.fst ⁻¹' U n) := by
        rw [← hc1, Measure.map_apply measurable_fst (hUm n)]
      rw [hQU, ← lintegral_indicator_const hT]
      refine le_trans ?_ hcost.le
      refine lintegral_mono_ae ?_
      filter_upwards [hDπ] with x hx
      by_cases hxT : x ∈ Prod.fst ⁻¹' U n
      · rw [Set.indicator_of_mem hxT]
        apply ENNReal.ofReal_le_ofReal
        have h1 : c ≤ Metric.infDist x.1 D := hxT
        have h2 := Metric.infDist_le_dist_of_mem (x := x.1) hx
        rw [dist_eq_norm] at h2
        linarith
      · rw [Set.indicator_of_notMem hxT]; exact zero_le
    have hle : ENNReal.ofReal c * Q (U n) ≤ 0 := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      rw [zero_add]
      have := key ε (by exact_mod_cast hε)
      simpa using this
    have := le_antisymm hle zero_le
    rcases mul_eq_zero.1 this with h | h
    · simp at h; linarith
    · exact h
  have hsub : {x | x ∉ D} ⊆ ⋃ n, U n := by
    intro x hx
    have hpos : 0 < Metric.infDist x D := (hDc.notMem_iff_infDist_pos hDne).1 hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨n, hn.le⟩
  rw [ae_iff]
  exact measure_mono_null hsub (measure_iUnion_null hU0)


lemma sum_ne_bot_s {N : ℕ} (v : Fin N → EReal) (h : ∀ j, v j ≠ ⊥) (s : Finset (Fin N)) :
    ∑ j ∈ s, v j ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨h a, ih⟩

lemma sum_ne_bot {N : ℕ} (v : Fin N → EReal) (h : ∀ j, v j ≠ ⊥) : ∑ j, v j ≠ ⊥ :=
  sum_ne_bot_s v h _

lemma sum_top {N : ℕ} (v : Fin N → EReal) (h : ∀ j, v j ≠ ⊥) (j0 : Fin N) (hj : v j0 = ⊤) :
    ∑ j, v j = ⊤ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), hj]
  exact EReal.top_add_of_ne_bot (sum_ne_bot_s v h _)

lemma coe_sum_s {N : ℕ} (σ : Fin N → ℝ) (s : Finset (Fin N)) :
    ∑ j ∈ s, (σ j : EReal) = ((∑ j ∈ s, σ j : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

lemma average_coe {N : ℕ} (hN : 1 ≤ N) (σ : Fin N → ℝ) :
    average (fun j => (σ j : EReal)) = (((N : ℝ)⁻¹ * ∑ j, σ j : ℝ) : EReal) := by
  unfold average scale
  have hne : (N : ℝ)⁻¹ ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rw [if_neg hne, EReal.coe_mul]
  congr 1
  exact coe_sum_s σ _

lemma average_ne_bot {N : ℕ} (hN : 1 ≤ N) (v : Fin N → EReal) (h : ∀ j, v j ≠ ⊥) :
    average v ≠ ⊥ := by
  unfold average scale
  have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rw [if_neg hpos.ne']
  have hs := sum_ne_bot v h
  intro hb
  rcases EReal.mul_eq_bot _ _ |>.1 hb with h1 | h1 | h1 | h1
  · exact EReal.coe_ne_bot _ h1.1
  · exact hs h1.2
  · exact EReal.coe_ne_top _ h1.1
  · exact absurd (EReal.coe_pos.2 hpos) (not_lt.2 h1.1.le)

lemma average_top {N : ℕ} (v : Fin N → EReal) (h : ∀ j, v j ≠ ⊥) (j0 : Fin N)
    (hj : v j0 = ⊤) : average v = ⊤ := by
  have hN : 1 ≤ N := by have := j0.2; omega
  unfold average scale
  have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rw [if_neg hpos.ne', sum_top v h j0 hj]
  exact EReal.mul_top_of_pos (by exact_mod_cast hpos)

lemma scale_nonneg {a : ℝ} (ha : 0 ≤ a) {v : EReal} (hv : 0 ≤ v) : 0 ≤ scale a v := by
  unfold scale
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by exact_mod_cast ha) hv



lemma expect_congr_ae {E : Type*} [MeasurableSpace E] (Q : Measure E) {F G : E → EReal}
    (h : ∀ᵐ x ∂Q, F x = G x) : expectation Q F = expectation Q G := by
  unfold expectation DupacovaWets.Consistency.expect
  have h1 : ∫⁻ x : NullMeasurableSpace E Q, (F x).toENNReal ∂Q.completion =
      ∫⁻ x : NullMeasurableSpace E Q, (G x).toENNReal ∂Q.completion := by
    apply lintegral_congr_ae
    have h' : ∀ᵐ x ∂Q.completion, F x = G x := h
    filter_upwards [h'] with x hx; rw [hx]
  have h2 : ∫⁻ x : NullMeasurableSpace E Q, (-F x).toENNReal ∂Q.completion =
      ∫⁻ x : NullMeasurableSpace E Q, (-G x).toENNReal ∂Q.completion := by
    apply lintegral_congr_ae
    have h' : ∀ᵐ x ∂Q.completion, F x = G x := h
    filter_upwards [h'] with x hx; rw [hx]
  rw [h1, h2]

lemma concentrated_of_ae {E : Type*} [MeasurableSpace E] {Z : Set E} (Q : Measure E)
    [IsProbabilityMeasure Q] (h : ∀ᵐ x ∂Q, x ∈ Z) : concentrated Z Q := by
  refine ⟨inferInstance, ?_⟩
  have : expectation Q (truncated Z (fun _ => (1:ℝ))) = expectation Q (fun _ => ((1:ℝ) : EReal)) := by
    apply expect_congr_ae
    filter_upwards [h] with x hx
    simp [truncated, hx]
  rw [this, expect_integrable Q (integrable_const (1:ℝ)) measurable_const]
  simp


lemma push_lemma {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N : ℕ} (data : Fin N → V p d)
    (Z : Set (V p d)) (hdata : ∀ j, data j ∈ Z)
    (Q : Measure (V p d)) [IsProbabilityMeasure Q] (A : Set (V p d)) (hA : MeasurableSet A)
    (hAZ : A ⊆ Z) (H : V p d → ℝ≥0∞) (hH : Measurable H) (hHA : ∀ x, x ∉ A → H x = 0)
    {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hW : WassersteinDRO.Duality.wassersteinDistance 1 Q
      (WassersteinDRO.Duality.empiricalDistribution data) ≤ ENNReal.ofReal θ) :
    ∃ Q' : Measure (V p d), IsProbabilityMeasure Q' ∧ (∀ᵐ x ∂Q', x ∈ Z) ∧
      WassersteinDRO.Duality.wassersteinDistance 1 Q'
        (WassersteinDRO.Duality.empiricalDistribution data) ≤ ENNReal.ofReal θ ∧
      ENNReal.ofReal (θ / (θ + δ)) * ∫⁻ x, H x ∂Q ≤ ∫⁻ x, H x ∂Q' := by
  classical
  obtain ⟨π, hc1, hc2, hcost⟩ := get_coupling hW hθ.le hδ
  set ν := WassersteinDRO.Duality.empiricalDistribution data with hν
  set T : V p d × V p d → V p d := fun x => if x.1 ∈ A then x.1 else x.2 with hT
  have hTm : Measurable T := Measurable.ite (measurable_fst hA) measurable_fst measurable_snd
  set a := ENNReal.ofReal (θ / (θ + δ)) with ha
  set b := ENNReal.ofReal (δ / (θ + δ)) with hb
  have hab : a + b = 1 := by
    rw [ha, hb, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div,
      div_self (by positivity : θ + δ ≠ 0), ENNReal.ofReal_one]
  set Q' := a • π.map T + b • ν with hQ'
  set γ := a • π.map (fun x => (T x, x.2)) + b • ν.map (fun y => (y, y)) with hγ
  have hTm2 : Measurable (fun x : V p d × V p d => (T x, x.2)) := hTm.prodMk measurable_snd
  have hdm : Measurable (fun y : V p d => (y, y)) := measurable_id.prodMk measurable_id
  have hπuniv : π Set.univ = 1 := by
    have : π Set.univ = (π.map Prod.fst) Set.univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
    rw [this, hc1]; simp
  have hνuniv : ν Set.univ = 1 := by
    have : ν Set.univ = (π.map Prod.snd) Set.univ := by rw [hc2]
    rw [this, Measure.map_apply measurable_snd MeasurableSet.univ]; exact hπuniv
  have hQ'prob : IsProbabilityMeasure Q' := by
    constructor
    rw [hQ', Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.map_apply hTm MeasurableSet.univ, Set.preimage_univ, hπuniv, hνuniv]
    simp [hab]
  have hDm : MeasurableSet (A ∪ Set.range data) :=
    hA.union (Set.finite_range data).measurableSet
  have hDπ : ∀ᵐ x ∂π, x.2 ∈ Set.range data := by
    refine ae_of_ae_map measurable_snd.aemeasurable ?_
    rw [hc2]; exact emp_ae data
  have hQ'ae : ∀ᵐ x ∂Q', x ∈ Z := by
    have h1 : ∀ᵐ x ∂Q', x ∈ A ∪ Set.range data := by
      rw [hQ', ae_add_measure_iff]
      constructor
      · refine Measure.ae_smul_measure ?_ a
        refine (ae_map_iff hTm.aemeasurable hDm).2 ?_
        filter_upwards [hDπ] with x hx
        by_cases hxA : x.1 ∈ A
        · simp only [hT, if_pos hxA]; exact Or.inl hxA
        · simp only [hT, if_neg hxA]; exact Or.inr hx
      · filter_upwards [Measure.ae_smul_measure (emp_ae data) b] with x hx using Or.inr hx
    filter_upwards [h1] with x hx
    rcases hx with hx | ⟨j, rfl⟩
    · exact hAZ hx
    · exact hdata j
  refine ⟨Q', hQ'prob, hQ'ae, ?_, ?_⟩
  · -- the Wasserstein bound via the coupling γ
    have hm1 : γ.map Prod.fst = Q' := by
      rw [hγ, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
        Measure.map_map measurable_fst hTm2, Measure.map_map measurable_fst hdm]
      have e1 : (Prod.fst ∘ fun x : V p d × V p d => (T x, x.2)) = T := rfl
      have e2 : (Prod.fst ∘ fun y : V p d => (y, y)) = id := rfl
      rw [e1, e2, Measure.map_id]
    have hm2 : γ.map Prod.snd = ν := by
      rw [hγ, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
        Measure.map_map measurable_snd hTm2, Measure.map_map measurable_snd hdm]
      have e1 : (Prod.snd ∘ fun x : V p d × V p d => (T x, x.2)) = Prod.snd := rfl
      have e2 : (Prod.snd ∘ fun y : V p d => (y, y)) = id := rfl
      rw [e1, e2, Measure.map_id, hc2, ← add_smul, hab, one_smul]
    unfold WassersteinDRO.Duality.wassersteinDistance
    rw [div_one, ENNReal.rpow_one]
    refine (iInf₂_le γ ⟨hm1, hm2⟩).trans ?_
    simp only [Real.rpow_one]
    have hnm : Measurable (fun x : V p d × V p d => ENNReal.ofReal ‖x.1 - x.2‖) := by fun_prop
    rw [hγ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_map hnm hTm2, lintegral_map hnm hdm]
    simp only [sub_self, norm_zero, ENNReal.ofReal_zero, lintegral_zero, smul_eq_mul, mul_zero,
      add_zero]
    have hle : ∫⁻ x, ENNReal.ofReal ‖T x - x.2‖ ∂π ≤ ENNReal.ofReal (θ + δ) := by
      refine le_trans (lintegral_mono fun x => ?_) hcost.le
      by_cases hxA : x.1 ∈ A
      · simp only [hT, if_pos hxA]; exact le_rfl
      · simp only [hT, if_neg hxA, sub_self, norm_zero, ENNReal.ofReal_zero]; exact zero_le
    calc a * ∫⁻ x, ENNReal.ofReal ‖T x - x.2‖ ∂π ≤ a * ENNReal.ofReal (θ + δ) := by gcongr
      _ = ENNReal.ofReal θ := by
        rw [ha, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
  · rw [hQ', lintegral_add_measure, lintegral_smul_measure, lintegral_map hH hTm]
    refine le_trans ?_ (le_add_of_le_of_nonneg le_rfl zero_le)
    rw [smul_eq_mul]
    gcongr
    rw [← hc1, lintegral_map hH measurable_fst]
    refine lintegral_mono fun x => ?_
    by_cases hxA : x.1 ∈ A
    · simp only [hT, if_pos hxA]; exact le_rfl
    · rw [hHA x.1 hxA]; exact zero_le


lemma limit_lemma {θ : ℝ} (hθ : 0 < θ) (v : ℝ≥0∞) (R : EReal)
    (h : ∀ δ : ℝ, 0 < δ → (((ENNReal.ofReal (θ / (θ + δ)) * v : ℝ≥0∞)) : EReal) ≤ R) :
    (v : EReal) ≤ R := by
  have hr : Tendsto (fun n : ℕ => θ / (θ + 1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : Tendsto (fun _ : ℕ => θ) atTop (𝓝 θ) := tendsto_const_nhds
    have := hc.div (hc.add h0)
      (by simp [hθ.ne'] : θ + 0 ≠ 0)
    simp only [add_zero, div_self hθ.ne'] at this; exact this
  have he : Tendsto (fun n : ℕ => ENNReal.ofReal (θ / (θ + 1 / ((n : ℝ) + 1))) * v) atTop (𝓝 v) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (θ / (θ + 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ENNReal.ofReal 1)) := ENNReal.tendsto_ofReal hr
    rw [ENNReal.ofReal_one] at h1
    have := ENNReal.Tendsto.mul_const h1 (b := v) (Or.inl one_ne_zero)
    simpa using this
  have he' := (continuous_coe_ennreal_ereal.tendsto v).comp he
  exact le_of_tendsto' he' fun n => h _ (by positivity)

theorem EC4 (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) (hd : 0 < d)
    (Ξ Z : Set (Vec p (Fin d))) (hZ : Z ⊆ Ξ)
    (N : ℕ) (hN : 1 ≤ N) (data : Fin N → Vec p (Fin d))
    (hdata : ∀ j, data j ∈ Z) (g : Ξ → ℝ) (hg : Measurable g)
    (hnonneg : ∀ z : Ξ, z.val ∈ Z → 0 ≤ g z) (θ : ℝ) (hθ : 0 ≤ θ) :
    transportWorst Ξ (WassersteinDRO.Duality.empiricalDistribution data) θ
        (truncated Z (extendFrom Ξ g)) =
      transportWorst Z (WassersteinDRO.Duality.empiricalDistribution data) θ
        (fun z => (extendFrom Ξ g z : EReal)) := by
  set F : Vec p (Fin d) → EReal := fun z => (extendFrom Ξ g z : EReal) with hF
  set Tr := truncated Z (extendFrom Ξ g) with hTr
  have hTrF : ∀ z ∈ Z, Tr z = F z := fun z hz => by simp [hTr, truncated, hz, hF]
  have hF0 : ∀ z ∈ Z, 0 ≤ F z := fun z hz => by
    simp only [hF, extendFrom, dif_pos (hZ hz)]
    exact_mod_cast hnonneg ⟨z, hZ hz⟩ hz
  have hTr0 : ∀ z, 0 ≤ Tr z := fun z => by
    by_cases hz : z ∈ Z
    · rw [hTrF z hz]; exact hF0 z hz
    · simp [hTr, truncated, hz]
  apply le_antisymm
  · unfold transportWorst
    refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun hW => ?_
    have hP : IsProbabilityMeasure Q := hQ.1
    set R := ⨆ (Q : Measure (Vec p (Fin d))) (_ : concentrated Z Q)
      (_ : WassersteinDRO.Duality.wassersteinDistance 1 Q
        (WassersteinDRO.Duality.empiricalDistribution data) ≤ ENNReal.ofReal θ),
      expectation Q F with hR
    have hRle : ∀ Q' : Measure (Vec p (Fin d)), IsProbabilityMeasure Q' →
        (∀ᵐ x ∂Q', x ∈ Z) → WassersteinDRO.Duality.wassersteinDistance 1 Q'
          (WassersteinDRO.Duality.empiricalDistribution data) ≤ ENNReal.ofReal θ →
        expectation Q' F ≤ R := by
      intro Q' hQ' hae hW'
      exact le_iSup_of_le Q' (le_iSup_of_le (concentrated_of_ae Q' hae) (le_iSup_of_le hW' le_rfl))
    rcases eq_or_lt_of_le hθ with h0 | hpos
    · subst h0
      have hD := ae_range_of_W0 hN data Q hW
      have hae : ∀ᵐ x ∂Q, x ∈ Z := by
        filter_upwards [hD] with x hx; obtain ⟨j, rfl⟩ := hx; exact hdata j
      rw [expect_congr_ae Q (G := F) (by filter_upwards [hae] with x hx using hTrF x hx)]
      exact hRle Q hP hae hW
    · -- positive radius
      set v := ∫⁻ x : NullMeasurableSpace (Vec p (Fin d)) Q, (Tr x).toENNReal ∂Q.completion with hv
      have hexp : expectation Q Tr = (v : EReal) := by
        unfold expectation DupacovaWets.Consistency.expect
        have h0 : ∫⁻ x : NullMeasurableSpace (Vec p (Fin d)) Q, (-Tr x).toENNReal ∂Q.completion = 0 := by
          have : ∀ x : NullMeasurableSpace (Vec p (Fin d)) Q, (-Tr x).toENNReal = 0 := fun x =>
            EReal.toENNReal_of_nonpos (by have := hTr0 x; exact EReal.neg_le_zero.2 this)
          simp only [this, lintegral_zero]
        rw [h0, EReal.coe_ennreal_zero, sub_zero]
        split_ifs with h
        · rw [← hv] at h; rw [h]; rfl
        · rfl
      rw [hexp]
      obtain ⟨h, hhm, hhle, hheq⟩ := exists_measurable_le_lintegral_eq (μ := Q.completion)
        (fun x : NullMeasurableSpace (Vec p (Fin d)) Q => (Tr x).toENNReal)
      have hnull : NullMeasurable (fun x : Vec p (Fin d) => h x) Q := hhm
      have hae := hnull.aemeasurable
      set h' := hae.mk _ with hh'def
      have hh' : (fun x : Vec p (Fin d) => h x) =ᵐ[Q] h' := hae.ae_eq_mk
      have hh'm : Measurable h' := hae.measurable_mk
      set Nn := toMeasurable Q {x | h x ≠ h' x} with hNn
      have hNn0 : Q Nn = 0 := by rw [hNn, measure_toMeasurable]; exact ae_iff.1 hh'
      set A := {x | 0 < h' x} \ Nn with hA
      have hAm : MeasurableSet A :=
        (measurableSet_lt measurable_const hh'm).diff (measurableSet_toMeasurable _ _)
      have hAeq : ∀ x ∈ A, h x = h' x := by
        intro x hx
        by_contra hne
        exact hx.2 (subset_toMeasurable Q _ hne)
      have hAZ : A ⊆ Z := by
        intro x hx
        by_contra hxZ
        have h1 : 0 < h x := by rw [hAeq x hx]; exact hx.1
        have h2 := hhle x
        have : Tr x = 0 := by simp [hTr, truncated, hxZ]
        simp only [this, EReal.toENNReal_zero] at h2
        exact absurd h2 (not_le.2 h1)
      set H := A.indicator h' with hHdef
      have hHm : Measurable H := hh'm.indicator hAm
      have hHA : ∀ x, x ∉ A → H x = 0 := fun x hx => Set.indicator_of_notMem hx _
      have hHle : ∀ x, H x ≤ (F x).toENNReal := by
        intro x
        by_cases hx : x ∈ A
        · rw [hHdef, Set.indicator_of_mem hx, ← hAeq x hx, ← hTrF x (hAZ hx)]; exact hhle x
        · rw [hHA x hx]; exact zero_le
      have hHint : ∫⁻ x, H x ∂Q = v := by
        have hHae : H =ᵐ[Q] h' := by
          have : ∀ᵐ x ∂Q, x ∉ Nn := measure_eq_zero_iff_ae_notMem.1 hNn0
          filter_upwards [this] with x hx
          by_cases hpos' : 0 < h' x
          · rw [hHdef, Set.indicator_of_mem (show x ∈ A from ⟨hpos', hx⟩)]
          · rw [hHdef, Set.indicator_of_notMem (fun hA' => hpos' hA'.1)]
            exact (le_antisymm (not_lt.1 hpos') zero_le).symm
        rw [lintegral_congr_ae hHae, ← lint_completion Q hh'm, hv, hheq]
        apply lintegral_congr_ae
        have : ∀ᵐ x ∂Q.completion, h x = h' x := hh'
        filter_upwards [this] with x hx; exact hx.symm
      refine limit_lemma hpos v _ fun δ hδ => ?_
      obtain ⟨Q', hQ'p, hQ'ae, hQ'W, hQ'int⟩ :=
        push_lemma data Z hdata Q A hAm hAZ H hHm hHA hpos hδ hW
      refine le_trans ?_ (hRle Q' hQ'p hQ'ae hQ'W)
      rw [hHint] at hQ'int
      unfold expectation DupacovaWets.Consistency.expect
      have hneg : ∫⁻ x : NullMeasurableSpace (Vec p (Fin d)) Q', (-F x).toENNReal ∂Q'.completion = 0 := by
        have hae' : ∀ᵐ x ∂Q'.completion, x ∈ Z := hQ'ae
        rw [lintegral_congr_ae (g := fun _ => 0)]
        · simp
        filter_upwards [hae'] with x hx
        exact EReal.toENNReal_of_nonpos (EReal.neg_le_zero.2 (hF0 x hx))
      have hpos2 : ∫⁻ x, H x ∂Q' ≤
          ∫⁻ x : NullMeasurableSpace (Vec p (Fin d)) Q', (F x).toENNReal ∂Q'.completion := by
        rw [← lint_completion Q' hHm]
        exact lintegral_mono fun x => hHle x
      rw [hneg, EReal.coe_ennreal_zero, sub_zero]
      split_ifs with hinf
      · exact le_top
      · exact_mod_cast hQ'int.trans hpos2
  · unfold transportWorst
    refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun hW => ?_
    have hP : IsProbabilityMeasure Q := hQ.1
    have hae := ae_of_concentrated hQ
    have hΞ : concentrated Ξ Q := concentrated_of_ae Q (by filter_upwards [hae] with x hx using hZ hx)
    refine le_iSup_of_le Q (le_iSup_of_le hΞ (le_iSup_of_le hW ?_))
    rw [expect_congr_ae Q (F := Tr) (G := F) (by filter_upwards [hae] with x hx using hTrF x hx)]

end BSSSampleRobust.Asymptotic.EC4Aux

open BSSSampleRobust.Asymptotic

theorem solution (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) (hd : 0 < d)
    (Ξ Z : Set (Vec p (Fin d))) (hZ : Z ⊆ Ξ)
    (N : ℕ) (hN : 1 ≤ N) (data : Fin N → Vec p (Fin d))
    (hdata : ∀ j, data j ∈ Z) (g : Ξ → ℝ) (hg : Measurable g)
    (hnonneg : ∀ z : Ξ, z.val ∈ Z → 0 ≤ g z) (θ : ℝ) (hθ : 0 ≤ θ) :
    transportWorst Ξ (WassersteinDRO.Duality.empiricalDistribution data) θ
        (truncated Z (extendFrom Ξ g)) =
      transportWorst Z (WassersteinDRO.Duality.empiricalDistribution data) θ
        (fun z => (extendFrom Ξ g z : EReal)) :=
  BSSSampleRobust.Asymptotic.EC4Aux.EC4 p d hd Ξ Z hZ N hN data hdata g hg hnonneg θ hθ
