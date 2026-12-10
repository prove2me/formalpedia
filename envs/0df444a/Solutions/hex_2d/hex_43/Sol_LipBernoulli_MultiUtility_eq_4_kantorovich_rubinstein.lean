-- Prove2me | solution 1 for LipBernoulli.MultiUtility.eq_4_kantorovich_rubinstein
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T05:30:35.379173+00:00
-- url     : https://prove2.me/submissions/6cfba3c5-a927-417d-b63b-5bf0bb1b0892

import Mathlib
import Definitions.hex_28.hex_c0.Def_LipBernoulli_MultiUtility_Setting

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace LipBernoulliKR

open LipBernoulli.MultiUtility

/-! ### 1. Moment bounds and integrability of Lipschitz functions -/

private lemma lintegral_edist_lt_top {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] {p : Measure X} (hp : p ∈ Delta1 X) (e : X) :
    ∫⁻ x, edist x e ∂p < ∞ := by
  have : IsProbabilityMeasure p := hp.1
  have h1 : ∃ x₀ : X, ∫⁻ x, edist x x₀ ∂p < ∞ := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨x₀, ?_⟩
    have hunion : (⋃ n : ℕ, {y : X | edist y x₀ ≤ (n : ℝ≥0∞)}) = Set.univ := by
      ext y; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
      exact ⟨n, by rw [edist_dist]; exact ENNReal.ofReal_le_of_le_toReal (by simpa using hn.le)⟩
    have hexN : ∃ N : ℕ, 0 < p {y : X | edist y x₀ ≤ (N : ℝ≥0∞)} := by
      by_contra h; push Not at h
      have huniv0 : p Set.univ = 0 := by
        rw [← hunion]; exact measure_iUnion_null fun n => le_antisymm (h n) zero_le
      simp at huniv0
    obtain ⟨N, hN_pos⟩ := hexN
    let B : Set X := {y : X | edist y x₀ ≤ (N : ℝ≥0∞)}
    have hB_meas : MeasurableSet B :=
      measurableSet_le (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable measurable_const
    let g : X × X → ℝ≥0∞ := Set.indicator (Set.univ ×ˢ B) (fun z => edist z.1 x₀ - (N : ℝ≥0∞))
    have hg_le : ∀ z : X × X, g z ≤ edist z.1 z.2 := fun z => by
      dsimp only [g]
      by_cases hz : z ∈ Set.univ ×ˢ B
      · rw [Set.indicator_of_mem hz]
        exact tsub_le_iff_right.mpr ((edist_triangle z.1 z.2 x₀).trans (add_le_add_right hz.2 _))
      · rw [Set.indicator_of_notMem hz]; exact zero_le
    have hg_int : ∫⁻ z, g z ∂(p.prod p) = (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) * p B := by
      have hmeas_f : Measurable (fun x : X => edist x x₀ - (N : ℝ≥0∞)) :=
        ((continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable).sub measurable_const
      have hg_eq : g = fun z : X × X => (edist z.1 x₀ - (N : ℝ≥0∞)) * Set.indicator B (fun _ => (1 : ℝ≥0∞)) z.2 := by
        ext ⟨x, y⟩; by_cases hy : y ∈ B <;> simp [g, hy]
      rw [hg_eq]
      have hprod_meas : Measurable (fun z : X × X =>
          (edist z.1 x₀ - (N : ℝ≥0∞)) * Set.indicator B (fun _ => (1 : ℝ≥0∞)) z.2) :=
        (hmeas_f.comp measurable_fst).mul ((measurable_const.indicator hB_meas).comp measurable_snd)
      rw [lintegral_prod _ hprod_meas.aemeasurable]
      simp_rw [lintegral_const_mul _ (measurable_const.indicator hB_meas),
        lintegral_indicator hB_meas, setLIntegral_const, one_mul, lintegral_mul_const _ hmeas_f]
    have hsub_lt : ∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p < ∞ := by
      have hprod_lt : (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) * p B < ∞ := by
        rw [← hg_int]; exact (lintegral_mono hg_le).trans_lt hp.2
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul hN_pos.ne'] at hprod_lt; exact lt_irrefl ∞ hprod_lt
    have hle_add : ∫⁻ x, edist x x₀ ∂p ≤ (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) + (N : ℝ≥0∞) * p Set.univ := by
      calc ∫⁻ x, edist x x₀ ∂p
          ≤ ∫⁻ x, ((edist x x₀ - (N : ℝ≥0∞)) + (N : ℝ≥0∞)) ∂p := lintegral_mono fun x => le_tsub_add
        _ = (∫⁻ x, (edist x x₀ - (N : ℝ≥0∞)) ∂p) + (N : ℝ≥0∞) * p Set.univ := by
            rw [lintegral_add_right _ measurable_const, lintegral_const]
    exact hle_add.trans_lt (ENNReal.add_lt_top.mpr ⟨hsub_lt, ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (measure_lt_top p _)⟩)
  obtain ⟨x₀, hx₀⟩ := h1
  have hle : ∫⁻ x, edist x e ∂p ≤ (∫⁻ x, edist x x₀ ∂p) + edist x₀ e * p Set.univ := by
    calc ∫⁻ x, edist x e ∂p
        ≤ ∫⁻ x, (edist x x₀ + edist x₀ e) ∂p := lintegral_mono fun x => edist_triangle x x₀ e
      _ = (∫⁻ x, edist x x₀ ∂p) + edist x₀ e * p Set.univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hx₀, ENNReal.mul_lt_top (edist_lt_top x₀ e) (measure_lt_top p _)⟩)

private lemma integrable_of_lipschitz {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] {p : Measure X} (hp : p ∈ Delta1 X) {u : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L u) :
    Integrable u p := by
  have : IsProbabilityMeasure p := hp.1
  obtain ⟨e⟩ := ‹Nonempty X›
  refine ⟨hL.continuous.measurable.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hle : ∫⁻ x, ‖u x‖ₑ ∂p ≤ ENNReal.ofReal |u e| * p Set.univ + (L : ℝ≥0∞) * ∫⁻ x, edist x e ∂p := by
    have hpt : ∀ x : X, ‖u x‖ₑ ≤ ENNReal.ofReal |u e| + (L : ℝ≥0∞) * edist x e := fun x => by
      have h1 : |u x| ≤ |u e| + (L : ℝ) * dist x e := by
        have hlip := hL.dist_le_mul x e; rw [Real.dist_eq] at hlip
        linarith [abs_sub_abs_le_abs_sub (u x) (u e)]
      calc ‖u x‖ₑ = ENNReal.ofReal |u x| := by rw [Real.enorm_eq_ofReal_abs]
        _ ≤ ENNReal.ofReal (|u e| + (L : ℝ) * dist x e) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal |u e| + (L : ℝ≥0∞) * edist x e := by
            rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg L.coe_nonneg dist_nonneg),
              ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← edist_dist]
    have hm : Measurable (fun x : X => edist x e) :=
      (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
    have hmL : Measurable (fun x : X => (L : ℝ≥0∞) * edist x e) := measurable_const.mul hm
    calc ∫⁻ x, ‖u x‖ₑ ∂p ≤ ∫⁻ x, (ENNReal.ofReal |u e| + (L : ℝ≥0∞) * edist x e) ∂p := lintegral_mono hpt
      _ = ENNReal.ofReal |u e| * p Set.univ + (L : ℝ≥0∞) * ∫⁻ x, edist x e ∂p := by
          rw [lintegral_add_right _ hmL, lintegral_const, lintegral_const_mul _ hm]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top p _),
     ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_edist_lt_top hp e)⟩)

/-! ### 2. Easy direction: `sup_{1-Lip} |∫ f dp - ∫ f dq| ≤ W₁(p, q)` -/

private lemma dual_le_w1 {X : Type*} [MetricSpace X] [Nonempty X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {p q : Measure X} (hp : p ∈ Delta1 X) (hq : q ∈ Delta1 X) :
    (⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal |∫ x, f x ∂p - ∫ x, f x ∂q|) ≤ W1 p q := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : IsProbabilityMeasure p := hp.1
  have : IsProbabilityMeasure q := hq.1
  refine iSup₂_le fun f hf => ?_
  unfold W1 RWPI.SqrtLasso.transportCost
  refine le_iInf₂ fun π ⟨hπ_prob, hπ_fst, hπ_snd⟩ => ?_
  have : IsProbabilityMeasure π := hπ_prob
  have hfp : Integrable f p := integrable_of_lipschitz hp hf
  have hfq : Integrable f q := integrable_of_lipschitz hq hf
  have h1 : ∫ x, f x ∂p = ∫ w, f w.1 ∂π := by
    rw [← hπ_fst, integral_map measurable_fst.aemeasurable hf.continuous.measurable.aestronglyMeasurable]
  have h2 : ∫ x, f x ∂q = ∫ w, f w.2 ∂π := by
    rw [← hπ_snd, integral_map measurable_snd.aemeasurable hf.continuous.measurable.aestronglyMeasurable]
  have hint1 : Integrable (fun w : X × X => f w.1) π :=
    (integrable_map_measure hf.continuous.measurable.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by rwa [hπ_fst])
  have hint2 : Integrable (fun w : X × X => f w.2) π :=
    (integrable_map_measure hf.continuous.measurable.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (by rwa [hπ_snd])
  rw [h1, h2, ← integral_sub hint1 hint2]
  calc ENNReal.ofReal |∫ w, (f w.1 - f w.2) ∂π|
      = ‖∫ w, (f w.1 - f w.2) ∂π‖ₑ := by rw [Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ w, ‖f w.1 - f w.2‖ₑ ∂π := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ w, edist w.1 w.2 ∂π := lintegral_mono fun w => by
        rw [Real.enorm_eq_ofReal_abs, edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [Real.dist_eq] using hf.dist_le_mul w.1 w.2

/-! ### 3. Finite measurable quantization on a separable metric space -/

private lemma exists_finite_quantizer {X : Type*} [MetricSpace X] [Nonempty X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : μ ∈ Delta1 X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset X) (T : X → X), Measurable T ∧ (∀ x, T x ∈ s) ∧
      ∫⁻ x, edist x (T x) ∂μ ≤ ENNReal.ofReal δ := by
  classical
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq X
  let B : ℕ → Set X := fun n => Metric.ball (d n) (δ / 2)
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n => Metric.isOpen_ball.measurableSet
  have hB_cover : (⋃ n : ℕ, B n) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true, B, Metric.mem_ball]
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd_dense x (δ / 2) (half_pos hδ)
    exact ⟨n, hn⟩
  let U : ℕ → Set X := fun N => ⋃ n < N, B n
  have hU_meas : ∀ N, MeasurableSet (U N) := fun N =>
    MeasurableSet.biUnion (Set.to_countable _) fun n _ => hB_meas n
  -- Tail integral `∫⁻ x in (U N)ᶜ, edist x (d 0) ∂μ → 0` as `N → ∞`
  have hdist_int : Integrable (fun x => dist x (d 0)) μ :=
    integrable_of_lipschitz hμ (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      simpa [Real.dist_eq] using abs_dist_sub_le x y (d 0))
  have htail_tend : Tendsto (fun N : ℕ => ∫ x, Set.indicator (U N)ᶜ (fun x => dist x (d 0)) x ∂μ)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x : X, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => dist x (d 0)) ?_ hdist_int ?_ ?_
    · intro N; exact hdist_int.aestronglyMeasurable.indicator (hU_meas N).compl
    · intro N; refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs]; by_cases hx : x ∈ (U N)ᶜ
      · rw [Set.indicator_of_mem hx, abs_of_nonneg dist_nonneg]
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact dist_nonneg
    · refine Eventually.of_forall fun x => ?_
      have hx_cov : x ∈ ⋃ n : ℕ, B n := by rw [hB_cover]; trivial
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx_cov
      refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN => ?_
      have hxU : x ∈ U N := mem_iUnion₂.mpr ⟨n₀, Nat.lt_of_lt_of_le (Nat.lt_succ_self n₀) hN, hn₀⟩
      rw [Set.indicator_of_notMem (by simp [hxU])]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail_tend) (δ / 2) (half_pos hδ)
  set N : ℕ := max N₀ 1
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  let E : ℕ → Set X := fun n => B n \ ⋃ j < n, B j
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n =>
    (hB_meas n).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ => hB_meas j)
  let s : Finset X := (Finset.range N).image d
  let T : X → X := fun x =>
    if h : ∃ n < N, x ∈ B n then d (Nat.find h) else d 0
  have hT_in_s : ∀ x, T x ∈ s := fun x => by
    dsimp only [T]
    split_ifs with h
    · exact Finset.mem_image.mpr ⟨Nat.find h, Finset.mem_range.mpr (Nat.find_spec h).1, rfl⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hN_pos, rfl⟩
  have hT_meas : Measurable T := by
    intro V _
    have hpre : T ⁻¹' V =
        (⋃ n ∈ (Finset.range N).filter (fun n => d n ∈ V), E n) ∪
        (if d 0 ∈ V then (U N)ᶜ else ∅) := by
      ext x
      by_cases hx : ∃ n < N, x ∈ B n
      · have hxU : x ∈ U N := by
          rcases hx with ⟨n, hn, hxn⟩; exact mem_iUnion₂.mpr ⟨n, hn, hxn⟩
        have hnotC : x ∉ (U N)ᶜ := by simp [hxU]
        set k := Nat.find hx
        have hk_lt : k < N := (Nat.find_spec hx).1
        have hk_mem : x ∈ B k := (Nat.find_spec hx).2
        have hk_E : x ∈ E k := ⟨hk_mem, by
          intro hprev; obtain ⟨j, hjlt, hxj⟩ := mem_iUnion₂.mp hprev
          exact Nat.find_min hx hjlt ⟨hjlt.trans hk_lt, hxj⟩⟩
        have hTx : T x = d k := by simp [T, hx, k]
        simp only [mem_preimage, hTx, mem_union, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
        constructor
        · intro hdk; left; exact ⟨k, ⟨hk_lt, hdk⟩, hk_E⟩
        · rintro (⟨n, ⟨hn, hdn⟩, hnE⟩ | hr)
          · have hnk : n = k := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Nat.find_min hx hlt ⟨hn, hnE.1⟩
              · exact hnE.2 (mem_iUnion₂.mpr ⟨k, hgt, hk_mem⟩)
            rwa [← hnk]
          · split_ifs at hr with h0
            · exact False.elim (hnotC hr)
            · exact False.elim hr
      · have hxU : x ∈ (U N)ᶜ := by
          intro hx'; obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx'; exact hx ⟨n, hn, hxn⟩
        have hTx : T x = d 0 := by simp [T, hx]
        simp only [mem_preimage, hTx, mem_union, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
        constructor
        · intro hd0; right; simp [hd0, hxU]
        · rintro (⟨n, ⟨hn, _⟩, hnE⟩ | hr)
          · exact False.elim (hx ⟨n, hn, hnE.1⟩)
          · split_ifs at hr with h0
            · exact h0
            · exact False.elim hr
    rw [hpre]
    refine (Finset.measurableSet_biUnion _ fun n _ => hE_meas n).union ?_
    split_ifs
    · exact (hU_meas N).compl
    · exact MeasurableSet.empty
  have hT_bound : ∀ x, edist x (T x) ≤ ENNReal.ofReal (δ / 2) + Set.indicator (U N)ᶜ (fun x => edist x (d 0)) x := fun x => by
    by_cases hx : ∃ n < N, x ∈ B n
    · have hTx : T x = d (Nat.find hx) := by simp [T, hx]
      rw [hTx, edist_dist]
      have hdist : dist x (d (Nat.find hx)) < δ / 2 := (Nat.find_spec hx).2
      exact (ENNReal.ofReal_le_ofReal hdist.le).trans le_self_add
    · have hxU : x ∈ (U N)ᶜ := by
        intro hx'; obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx'; exact hx ⟨n, hn, hxn⟩
      have hTx : T x = d 0 := by simp [T, hx]
      rw [hTx, Set.indicator_of_mem hxU]
      exact le_add_self
  have htail_lint : ∫⁻ x, Set.indicator (U N)ᶜ (fun x => edist x (d 0)) x ∂μ ≤ ENNReal.ofReal (δ / 2) := by
    have h1 := hN₀ N hN_ge
    rw [Real.dist_eq, sub_zero] at h1
    have hnn : 0 ≤ ∫ x, Set.indicator (U N)ᶜ (fun x => dist x (d 0)) x ∂μ :=
      integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => dist_nonneg) x
    rw [abs_of_nonneg hnn] at h1
    have hint_ind : Integrable (Set.indicator (U N)ᶜ (fun x => dist x (d 0))) μ :=
      hdist_int.indicator (hU_meas N).compl
    have heq : ∫⁻ x, Set.indicator (U N)ᶜ (fun x => edist x (d 0)) x ∂μ =
        ENNReal.ofReal (∫ x, Set.indicator (U N)ᶜ (fun x => dist x (d 0)) x ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_ind
            (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => dist_nonneg) x)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ (U N)ᶜ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, edist_dist]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
    rw [heq]; exact ENNReal.ofReal_le_ofReal h1.le
  refine ⟨s, T, hT_meas, hT_in_s, ?_⟩
  have hm_ind : Measurable (Set.indicator (U N)ᶜ (fun x => edist x (d 0))) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.indicator (hU_meas N).compl
  calc ∫⁻ x, edist x (T x) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (δ / 2) + Set.indicator (U N)ᶜ (fun x => edist x (d 0)) x) ∂μ :=
        lintegral_mono hT_bound
    _ = ENNReal.ofReal (δ / 2) * μ Set.univ + ∫⁻ x, Set.indicator (U N)ᶜ (fun x => edist x (d 0)) x ∂μ := by
        rw [lintegral_add_right _ hm_ind, lintegral_const]
    _ = ENNReal.ofReal (δ / 2) + ∫⁻ x, Set.indicator (U N)ᶜ (fun x => edist x (d 0)) x ∂μ := by
        rw [measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add le_rfl htail_lint
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

/-! ### 4. Finite optimal transport duality via compact simplex separation -/

private lemma finite_ot_duality {ι : Type*} [Fintype ι] [Nonempty ι]
    (pw qw : ι → ℝ) (hpw_nn : ∀ a, 0 ≤ pw a) (hpw_sum : ∑ a, pw a = 1)
    (hqw_nn : ∀ b, 0 ≤ qw b) (hqw_sum : ∑ b, qw b = 1)
    (c : ι × ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : ι × ι → ℝ) (φ ψ : ι → ℝ),
      (∀ z, 0 ≤ A z) ∧
      (∀ a, ∑ b, A (a, b) = pw a) ∧
      (∀ b, ∑ a, A (a, b) = qw b) ∧
      (∀ a b, φ a + ψ b ≤ c (a, b)) ∧
      ∑ z, A z * c z - ε ≤ ∑ a, pw a * φ a + ∑ b, qw b * ψ b := by
  classical
  -- Step 1: Compactness of coupling polytope `Coup` yields an optimal coupling `A*`
  let Coup : Set (ι × ι → ℝ) :=
    {A | (∀ z, 0 ≤ A z) ∧ (∀ a, ∑ b, A (a, b) = pw a) ∧ (∀ b, ∑ a, A (a, b) = qw b)}
  have hCoup_ne : Coup.Nonempty := ⟨fun z => pw z.1 * qw z.2,
    fun z => mul_nonneg (hpw_nn z.1) (hqw_nn z.2),
    fun a => by dsimp only; rw [← Finset.mul_sum, hqw_sum, mul_one],
    fun b => by dsimp only; rw [← Finset.sum_mul, hpw_sum, one_mul]⟩
  have hCoup_comp : IsCompact Coup := by
    have hbox : IsCompact (Set.univ.pi fun _ : ι × ι => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : Coup ⊆ Set.univ.pi fun _ : ι × ι => Set.Icc (0 : ℝ) 1 := by
      intro A hA z _
      refine ⟨hA.1 z, ?_⟩
      have h1 : A z ≤ ∑ b, A (z.1, b) :=
        Finset.single_le_sum (f := fun b => A (z.1, b)) (fun b _ => hA.1 (z.1, b)) (Finset.mem_univ z.2)
      have h2 : pw z.1 ≤ ∑ a, pw a :=
        Finset.single_le_sum (f := pw) (fun a _ => hpw_nn a) (Finset.mem_univ z.1)
      linarith [hA.2.1 z.1]
    have hcl : IsClosed Coup := by
      have h1 : IsClosed {A : ι × ι → ℝ | ∀ z, 0 ≤ A z} := by
        rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)
      have h2 : IsClosed {A : ι × ι → ℝ | ∀ a, ∑ b, A (a, b) = pw a} := by
        rw [Set.ofPred_forall]; exact isClosed_iInter fun a => isClosed_eq
          (continuous_finsetSum _ fun b _ => continuous_apply (a, b)) continuous_const
      have h3 : IsClosed {A : ι × ι → ℝ | ∀ b, ∑ a, A (a, b) = qw b} := by
        rw [Set.ofPred_forall]; exact isClosed_iInter fun b => isClosed_eq
          (continuous_finsetSum _ fun a _ => continuous_apply (a, b)) continuous_const
      exact h1.inter (h2.inter h3)
    exact hbox.of_isClosed_subset hcl hsub
  have hcost_cont : Continuous (fun A : ι × ι → ℝ => ∑ z, A z * c z) :=
    continuous_finsetSum _ fun z _ => (continuous_apply z).mul continuous_const
  obtain ⟨Astar, hAstar_mem, hAstar_min⟩ := hCoup_comp.exists_isMinOn hCoup_ne hcost_cont.continuousOn
  set M : ℝ := ∑ z, Astar z * c z
  -- Step 2: Compact convex image `K₁` of `Δ × [0, 1]`
  let Δ : Set (ι × ι → ℝ) := {A | (∀ z, 0 ≤ A z) ∧ ∑ z, A z = 1}
  have hΔ_comp : IsCompact Δ := by
    have hbox : IsCompact (Set.univ.pi fun _ : ι × ι => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : Δ ⊆ Set.univ.pi fun _ : ι × ι => Set.Icc (0 : ℝ) 1 := by
      intro A hA z _
      exact ⟨hA.1 z, by
        have := Finset.single_le_sum (f := A) (fun w _ => hA.1 w) (Finset.mem_univ z)
        linarith [hA.2]⟩
    have hcl : IsClosed Δ := by
      have h1 : IsClosed {A : ι × ι → ℝ | ∀ z, 0 ≤ A z} := by
        rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)
      exact h1.inter (isClosed_eq (continuous_finsetSum _ fun z _ => continuous_apply z) continuous_const)
    exact hbox.of_isClosed_subset hcl hsub
  have hΔ_conv : Convex ℝ Δ := by
    rintro A₁ ⟨h1nn, h1s⟩ A₂ ⟨h2nn, h2s⟩ a b ha hb hab
    refine ⟨fun z => add_nonneg (mul_nonneg ha (h1nn z)) (mul_nonneg hb (h2nn z)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h1s, h2s]
    linarith
  let Φ : (ι × ι → ℝ) × ℝ → (ι → ℝ) × (ι → ℝ) × ℝ :=
    fun p => (fun a => ∑ b, p.1 (a, b), fun b => ∑ a, p.1 (a, b), (∑ z, p.1 z * c z) + p.2)
  have hΦ_cont : Continuous Φ :=
    (continuous_pi fun a => continuous_finsetSum _ fun b _ => (continuous_apply (a, b)).comp continuous_fst).prodMk
      ((continuous_pi fun b => continuous_finsetSum _ fun a _ => (continuous_apply (a, b)).comp continuous_fst).prodMk
        ((hcost_cont.comp continuous_fst).add continuous_snd))
  let K₁ : Set ((ι → ℝ) × (ι → ℝ) × ℝ) := Φ '' (Δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK₁_cl : IsClosed K₁ := (hΔ_comp.prod isCompact_Icc).image hΦ_cont |>.isClosed
  have hK₁_conv : Convex ℝ K₁ := by
    rintro _ ⟨⟨A₁, r₁⟩, ⟨hA₁, hr₁⟩, rfl⟩ _ ⟨⟨A₂, r₂⟩, ⟨hA₂, hr₂⟩, rfl⟩ s t hs ht hst
    refine ⟨(s • A₁ + t • A₂, s * r₁ + t * r₂),
      ⟨hΔ_conv hA₁ hA₂ hs ht hst, convex_Icc 0 1 hr₁ hr₂ hs ht hst⟩, ?_⟩
    ext a
    · simp only [Φ, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    · simp only [Φ, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    · simp only [Φ, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  have hnot_mem : (pw, qw, M - ε) ∉ K₁ := by
    rintro ⟨⟨A, r⟩, ⟨⟨hAnn, _⟩, hr0, _⟩, hEq⟩
    have h1 : (fun a => ∑ b, A (a, b)) = pw := congrArg Prod.fst hEq
    have h2 : (fun b => ∑ a, A (a, b)) = qw := congrArg (fun x => x.2.1) hEq
    have h3 : (∑ z, A z * c z) + r = M - ε := congrArg (fun x => x.2.2) hEq
    have hA_Coup : A ∈ Coup := ⟨hAnn, fun a => congrFun h1 a, fun b => congrFun h2 b⟩
    have hmin : M ≤ ∑ z, A z * c z := hAstar_min hA_Coup
    linarith
  -- Step 3: Separate `(pw, qw, M - ε)` from `K₁` via Hahn-Banach
  obtain ⟨ℓ, β, hℓx, hℓK⟩ := geometric_hahn_banach_point_closed hK₁_conv hK₁_cl hnot_mem
  let φ0 : ι → ℝ := fun a => -ℓ (Pi.single a 1, 0, 0)
  let ψ0 : ι → ℝ := fun b => -ℓ (0, Pi.single b 1, 0)
  let α : ℝ := ℓ (0, 0, 1)
  have hℓ_exp : ∀ (u v : ι → ℝ) (t : ℝ), ℓ (u, v, t) = -(∑ a, u a * φ0 a) - (∑ b, v b * ψ0 b) + α * t := by
    intro u v t
    have hdecomp : (u, v, t) =
        (∑ a : ι, u a • (Pi.single a (1 : ℝ), (0 : ι → ℝ), (0 : ℝ))) +
        (∑ b : ι, v b • ((0 : ι → ℝ), Pi.single b (1 : ℝ), (0 : ℝ))) +
        t • ((0 : ι → ℝ), (0 : ι → ℝ), (1 : ℝ)) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    conv_lhs => rw [hdecomp]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, φ0, ψ0, α]
    simp only [mul_neg, Finset.sum_neg_distrib, neg_neg]
    ring
  have hAstar_Δ : Astar ∈ Δ := ⟨hAstar_mem.1, by
    rw [Fintype.sum_prod_type]
    calc ∑ a, ∑ b, Astar (a, b) = ∑ a, pw a := Finset.sum_congr rfl fun a _ => hAstar_mem.2.1 a
      _ = 1 := hpw_sum⟩
  have hM_in_K₁ : (pw, qw, M) ∈ K₁ :=
    ⟨(Astar, 0), ⟨hAstar_Δ, le_rfl, zero_le_one⟩, by
      ext a
      · exact hAstar_mem.2.1 a
      · exact hAstar_mem.2.2 a
      · simp [Φ, M]⟩
  have hM_gt : β < ℓ (pw, qw, M) := hℓK _ hM_in_K₁
  rw [hℓ_exp] at hℓx hM_gt
  have hα_pos : 0 < α := by nlinarith
  -- Step 4: Divide by `α > 0` and shift by `β / α`
  let φ : ι → ℝ := fun a => φ0 a / α + β / α
  let ψ : ι → ℝ := fun b => ψ0 b / α
  refine ⟨Astar, φ, ψ, hAstar_mem.1, hAstar_mem.2.1, hAstar_mem.2.2, ?_, ?_⟩
  · intro a b
    have hvert : (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ), c (a, b)) ∈ K₁ := by
      refine ⟨(Pi.single (a, b) 1, 0), ⟨⟨fun z => by
        by_cases hz : z = (a, b) <;> simp [hz], by simp⟩, le_rfl, zero_le_one⟩, ?_⟩
      ext j
      · simp only [Φ, Pi.single_apply]
        rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [hb']) (fun h => absurd (Finset.mem_univ b) h)]
        by_cases hja : j = a <;> simp [hja]
      · simp only [Φ, Pi.single_apply]
        rw [Finset.sum_eq_single a (fun a' _ ha' => by simp [ha']) (fun h => absurd (Finset.mem_univ a) h)]
        by_cases hjb : j = b <;> simp [hjb]
      · simp only [Φ, add_zero]
        rw [Finset.sum_eq_single (a, b) (fun z _ hz => by simp [Pi.single_eq_of_ne hz])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
    have hlt := hℓK _ hvert
    rw [hℓ_exp] at hlt
    have hsum1 : ∑ a' : ι, (Pi.single a (1 : ℝ) : ι → ℝ) a' * φ0 a' = φ0 a := by
      rw [Finset.sum_eq_single a (fun a' _ ha' => by simp [Pi.single_eq_of_ne ha'])
        (fun h => absurd (Finset.mem_univ a) h)]; simp
    have hsum2 : ∑ b' : ι, (Pi.single b (1 : ℝ) : ι → ℝ) b' * ψ0 b' = ψ0 b := by
      rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [Pi.single_eq_of_ne hb'])
        (fun h => absurd (Finset.mem_univ b) h)]; simp
    rw [hsum1, hsum2] at hlt
    have hdiv : (φ0 a + β + ψ0 b) / α ≤ c (a, b) := by
      rw [div_le_iff₀ hα_pos]; linarith
    dsimp only [φ, ψ]; linarith [add_div (φ0 a + β) (ψ0 b) α, add_div (φ0 a) β α]
  · have hsum_φ : ∑ a, pw a * φ a = (∑ a, pw a * φ0 a) / α + β / α := by
      simp only [φ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpw_sum, one_mul, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun a _ => by ring
    have hsum_ψ : ∑ b, qw b * ψ b = (∑ b, qw b * ψ0 b) / α := by
      simp only [ψ, Finset.sum_div]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum_φ, hsum_ψ]
    have hmul : α * (M - ε) < (∑ a, pw a * φ0 a) + β + (∑ b, qw b * ψ0 b) := by linarith
    have hdiv : M - ε < ((∑ a, pw a * φ0 a) + β + (∑ b, qw b * ψ0 b)) / α :=
      (lt_div_iff₀ hα_pos).mpr (by linarith)
    linarith [add_div ((∑ a, pw a * φ0 a) + β) (∑ b, qw b * ψ0 b) α, add_div (∑ a, pw a * φ0 a) β α]

/-! ### 5. Hard direction: `W₁(p, q) ≤ sup_{1-Lip} |∫ f dp - ∫ f dq| + ε` -/

private lemma w1_le_dual_add {X : Type*} [MetricSpace X] [Nonempty X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} (hμ : μ ∈ Delta1 X) (hν : ν ∈ Delta1 X) {ε : ℝ} (hε : 0 < ε) :
    W1 μ ν ≤ (⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
      ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν|) + ENNReal.ofReal ε := by
  classical
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  set R : ℝ≥0∞ := ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
    ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν|
  set δ : ℝ := ε / 5
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨s, T, hT_m, hT_s, hT_err⟩ := exists_finite_quantizer hμ hδ
  obtain ⟨s', T', hT'_m, hT'_s, hT'_err⟩ := exists_finite_quantizer hν hδ
  let t : Finset X := s ∪ s'
  let ι := {a : X // a ∈ t}
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : Nonempty ι := ⟨⟨T x₀, Finset.mem_union_left _ (hT_s x₀)⟩⟩
  let Td : X → ι := fun x => ⟨T x, Finset.mem_union_left _ (hT_s x)⟩
  let T'd : X → ι := fun y => ⟨T' y, Finset.mem_union_right _ (hT'_s y)⟩
  have hTd_m : Measurable Td := hT_m.subtype_mk
  have hT'd_m : Measurable T'd := hT'_m.subtype_mk
  have hpart_μ : ∀ E : Set X, MeasurableSet E → ∑ a : ι, μ (E ∩ Td ⁻¹' {a}) = μ E := fun E hE => by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι) (fun a => E ∩ Td ⁻¹' {a}) :=
      fun a _ b _ hab => disjoint_left.mpr fun x hxa hxb => hab (hxa.2.symm.trans hxb.2)
    rw [← measure_biUnion_finset hdisj fun a _ => hE.inter (hTd_m (measurableSet_singleton a))]
    congr 1; ext x; simp only [Finset.mem_univ, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, exists_true_left]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨Td x, hx, rfl⟩⟩
  have hpart_ν : ∀ E : Set X, MeasurableSet E → ∑ b : ι, ν (E ∩ T'd ⁻¹' {b}) = ν E := fun E hE => by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι) (fun b => E ∩ T'd ⁻¹' {b}) :=
      fun a _ b _ hab => disjoint_left.mpr fun x hxa hxb => hab (hxa.2.symm.trans hxb.2)
    rw [← measure_biUnion_finset hdisj fun b _ => hE.inter (hT'd_m (measurableSet_singleton b))]
    congr 1; ext x; simp only [Finset.mem_univ, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, exists_true_left]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨T'd x, hx, rfl⟩⟩
  let pwE : ι → ℝ≥0∞ := fun a => μ (Td ⁻¹' {a})
  let qwE : ι → ℝ≥0∞ := fun b => ν (T'd ⁻¹' {b})
  have hpwE_sum : ∑ a : ι, pwE a = 1 := by
    simpa [pwE] using (hpart_μ Set.univ MeasurableSet.univ).trans measure_univ
  have hqwE_sum : ∑ b : ι, qwE b = 1 := by
    simpa [qwE] using (hpart_ν Set.univ MeasurableSet.univ).trans measure_univ
  let pw : ι → ℝ := fun a => (pwE a).toReal
  let qw : ι → ℝ := fun b => (qwE b).toReal
  have hpw_sum : ∑ a : ι, pw a = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => measure_ne_top μ _, hpwE_sum]; simp
  have hqw_sum : ∑ b : ι, qw b = 1 := by
    rw [← ENNReal.toReal_sum fun b _ => measure_ne_top ν _, hqwE_sum]; simp
  let c : ι × ι → ℝ := fun z => dist z.1.1 z.2.1
  obtain ⟨A, φ, ψ, hAnn, hA_fst, hA_snd, hfeas, hdual_ineq⟩ :=
    finite_ot_duality pw qw (fun _ => ENNReal.toReal_nonneg) hpw_sum
      (fun _ => ENNReal.toReal_nonneg) hqw_sum c hδ
  -- Construct 1-Lipschitz McShane extension `G : X → ℝ` from `c`-transform `g : ι → ℝ`
  let g : ι → ℝ := fun a => ⨅ b : ι, (dist a.1 b.1 - ψ b)
  have hbdd_g : ∀ a : ι, BddBelow (Set.range fun b : ι => dist a.1 b.1 - ψ b) := fun _ => Finite.bddBelow_range _
  have hφ_le_g : ∀ a : ι, φ a ≤ g a := fun a => le_ciInf fun b => by linarith [hfeas a b]
  have hψ_le_ng : ∀ b : ι, ψ b ≤ -g b := fun b => by
    have h1 := ciInf_le (hbdd_g b) b; rw [dist_self, zero_sub] at h1; linarith
  have hg_lip : ∀ a a' : ι, g a - g a' ≤ dist a.1 a'.1 := fun a a' => by
    have h1 : g a - dist a.1 a'.1 ≤ g a' := le_ciInf fun b => by
      have hb := ciInf_le (hbdd_g a) b
      linarith [dist_triangle a.1 a'.1 b.1]
    linarith
  let G : X → ℝ := fun x => ⨅ a : ι, (g a + dist x a.1)
  have hbdd_G : ∀ x : X, BddBelow (Set.range fun a : ι => g a + dist x a.1) := fun _ => Finite.bddBelow_range _
  have hG_lip : LipschitzWith 1 G := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have hstep : ∀ u v : X, G u - G v ≤ dist u v := fun u v => by
      have h1 : G u - dist u v ≤ G v := le_ciInf fun a => by
        have ha := ciInf_le (hbdd_G u) a
        linarith [dist_triangle u v a.1]
      linarith
    exact ⟨by linarith [hstep y x, dist_comm y x], hstep x y⟩
  have hG_eq : ∀ a : ι, G a.1 = g a := fun a => le_antisymm
    (by have h1 := ciInf_le (hbdd_G a.1) a; rwa [dist_self, add_zero] at h1)
    (le_ciInf fun a' => by linarith [hg_lip a a'])
  -- Relate finite sums `∑ pw * g` and `∑ qw * g` to `∫ G(T x) dμ` and `∫ G(T' y) dν`
  have hsum_Gμ : ∑ a : ι, pw a * g a = ∫ x, G (T x) ∂μ := by
    have hfun : (fun x => G (T x)) = fun x => ∑ a : ι, Set.indicator (Td ⁻¹' {a}) (fun _ => g a) x := by
      ext x
      rw [Finset.sum_eq_single (Td x) (fun a _ ha => Set.indicator_of_notMem (by simp [ha.symm]) _)
        (fun h => absurd (Finset.mem_univ _) h), Set.indicator_of_mem (by simp)]
      exact hG_eq (Td x)
    rw [hfun, integral_finsetSum _ fun a _ => (integrable_const (g a)).indicator (hTd_m (measurableSet_singleton a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_indicator (hTd_m (measurableSet_singleton a)), setIntegral_const, smul_eq_mul,
        Measure.real_def]
  have hsum_Gν : ∑ b : ι, qw b * g b = ∫ y, G (T' y) ∂ν := by
    have hfun : (fun y => G (T' y)) = fun y => ∑ b : ι, Set.indicator (T'd ⁻¹' {b}) (fun _ => g b) y := by
      ext y
      rw [Finset.sum_eq_single (T'd y) (fun b _ hb => Set.indicator_of_notMem (by simp [hb.symm]) _)
        (fun h => absurd (Finset.mem_univ _) h), Set.indicator_of_mem (by simp)]
      exact hG_eq (T'd y)
    rw [hfun, integral_finsetSum _ fun b _ => (integrable_const (g b)).indicator (hT'd_m (measurableSet_singleton b))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_indicator (hT'd_m (measurableSet_singleton b)), setIntegral_const, smul_eq_mul,
        Measure.real_def]
  have hAcost_le : ∑ z, A z * c z ≤ ∫ x, G (T x) ∂μ - ∫ y, G (T' y) ∂ν + δ := by
    have h1 : ∑ a : ι, pw a * φ a ≤ ∑ a : ι, pw a * g a :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hφ_le_g a) ENNReal.toReal_nonneg
    have h2 : ∑ b : ι, qw b * ψ b ≤ -∑ b : ι, qw b * g b := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (hψ_le_ng b) ENNReal.toReal_nonneg
    rw [← hsum_Gμ, ← hsum_Gν]; linarith
  -- Bound `∫ G(T x) dμ - ∫ G x dμ ≤ δ` and `∫ G y dν - ∫ G(T' y) dν ≤ δ`
  have hGT_int : Integrable (fun x => G (T x)) μ :=
    (integrable_const (∑ a : ι, |g a|)).mono'
      (hG_lip.continuous.measurable.comp hT_m).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, show G (T x) = g (Td x) from hG_eq (Td x)]
        exact Finset.single_le_sum (f := fun a : ι => |g a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (Td x)))
  have hGT'_int : Integrable (fun y => G (T' y)) ν :=
    (integrable_const (∑ b : ι, |g b|)).mono'
      (hG_lip.continuous.measurable.comp hT'_m).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, show G (T' y) = g (T'd y) from hG_eq (T'd y)]
        exact Finset.single_le_sum (f := fun b : ι => |g b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (T'd y)))
  have hG_int_μ := integrable_of_lipschitz hμ hG_lip
  have hG_int_ν := integrable_of_lipschitz hν hG_lip
  have hT_dist_int : Integrable (fun x => dist x (T x)) μ := by
    have h0 : Integrable (fun x => dist x x₀) μ :=
      integrable_of_lipschitz hμ (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
        simpa [Real.dist_eq] using abs_dist_sub_le x y x₀)
    refine (h0.add (integrable_const (∑ a : ι, dist a.1 x₀))).mono'
      (continuous_dist.measurable.comp (measurable_id.prodMk hT_m)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    have hle : dist (T x) x₀ ≤ ∑ a : ι, dist a.1 x₀ :=
      Finset.single_le_sum (f := fun a : ι => dist a.1 x₀) (fun _ _ => dist_nonneg) (Finset.mem_univ (Td x))
    change dist x (T x) ≤ dist x x₀ + ∑ a : ι, dist a.1 x₀
    linarith [dist_triangle x x₀ (T x), dist_comm x₀ (T x)]
  have hT'_dist_int : Integrable (fun y => dist y (T' y)) ν := by
    have h0 : Integrable (fun y => dist y x₀) ν :=
      integrable_of_lipschitz hν (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
        simpa [Real.dist_eq] using abs_dist_sub_le x y x₀)
    refine (h0.add (integrable_const (∑ b : ι, dist b.1 x₀))).mono'
      (continuous_dist.measurable.comp (measurable_id.prodMk hT'_m)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    have hle : dist (T' y) x₀ ≤ ∑ b : ι, dist b.1 x₀ :=
      Finset.single_le_sum (f := fun b : ι => dist b.1 x₀) (fun _ _ => dist_nonneg) (Finset.mem_univ (T'd y))
    change dist y (T' y) ≤ dist y x₀ + ∑ b : ι, dist b.1 x₀
    linarith [dist_triangle y x₀ (T' y), dist_comm x₀ (T' y)]
  have hdiff_μ : ENNReal.ofReal (∫ x, G (T x) ∂μ - ∫ x, G x ∂μ) ≤ ENNReal.ofReal δ := by
    have h1 : ∫ x, G (T x) ∂μ - ∫ x, G x ∂μ ≤ ∫ x, dist x (T x) ∂μ := by
      rw [← integral_sub hGT_int hG_int_μ]
      refine integral_mono (hGT_int.sub hG_int_μ) hT_dist_int fun x => ?_
      have h := hG_lip.dist_le_mul (T x) x
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm (T x) x] at h
      exact (le_abs_self _).trans h
    calc ENNReal.ofReal (∫ x, G (T x) ∂μ - ∫ x, G x ∂μ)
        ≤ ENNReal.ofReal (∫ x, dist x (T x) ∂μ) := ENNReal.ofReal_le_ofReal h1
      _ = ∫⁻ x, edist x (T x) ∂μ := by
          rw [ofReal_integral_eq_lintegral_ofReal hT_dist_int (Eventually.of_forall fun _ => dist_nonneg)]
          exact lintegral_congr fun x => (edist_dist x (T x)).symm
      _ ≤ ENNReal.ofReal δ := hT_err
  have hdiff_ν : ENNReal.ofReal (∫ y, G y ∂ν - ∫ y, G (T' y) ∂ν) ≤ ENNReal.ofReal δ := by
    have h1 : ∫ y, G y ∂ν - ∫ y, G (T' y) ∂ν ≤ ∫ y, dist y (T' y) ∂ν := by
      rw [← integral_sub hG_int_ν hGT'_int]
      refine integral_mono (hG_int_ν.sub hGT'_int) hT'_dist_int fun y => ?_
      have h := hG_lip.dist_le_mul y (T' y)
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
      exact (le_abs_self _).trans h
    calc ENNReal.ofReal (∫ y, G y ∂ν - ∫ y, G (T' y) ∂ν)
        ≤ ENNReal.ofReal (∫ y, dist y (T' y) ∂ν) := ENNReal.ofReal_le_ofReal h1
      _ = ∫⁻ y, edist y (T' y) ∂ν := by
          rw [ofReal_integral_eq_lintegral_ofReal hT'_dist_int (Eventually.of_forall fun _ => dist_nonneg)]
          exact lintegral_congr fun y => (edist_dist y (T' y)).symm
      _ ≤ ENNReal.ofReal δ := hT'_err
  have hAcost_R : ENNReal.ofReal (∑ z, A z * c z) ≤ R + ENNReal.ofReal (3 * δ) := by
    have hG_R : ENNReal.ofReal (∫ x, G x ∂μ - ∫ y, G y ∂ν) ≤ R :=
      (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
        (le_iSup₂ (f := fun (f : X → ℝ) (_ : LipschitzWith 1 f) =>
          ENNReal.ofReal |∫ x, f x ∂μ - ∫ y, f y ∂ν|) G hG_lip)
    have hdecomp : ∫ x, G (T x) ∂μ - ∫ y, G (T' y) ∂ν + δ =
        (∫ x, G x ∂μ - ∫ y, G y ∂ν) + (∫ x, G (T x) ∂μ - ∫ x, G x ∂μ) +
        (∫ y, G y ∂ν - ∫ y, G (T' y) ∂ν) + δ := by ring
    calc ENNReal.ofReal (∑ z, A z * c z)
        ≤ ENNReal.ofReal (∫ x, G (T x) ∂μ - ∫ y, G (T' y) ∂ν + δ) := ENNReal.ofReal_le_ofReal hAcost_le
      _ ≤ ENNReal.ofReal (∫ x, G x ∂μ - ∫ y, G y ∂ν) +
          ENNReal.ofReal (∫ x, G (T x) ∂μ - ∫ x, G x ∂μ) +
          ENNReal.ofReal (∫ y, G y ∂ν - ∫ y, G (T' y) ∂ν) + ENNReal.ofReal δ := by
          rw [hdecomp]
          exact ENNReal.ofReal_add_le.trans
            (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)) le_rfl)
      _ ≤ R + ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ :=
          add_le_add (add_le_add (add_le_add hG_R hdiff_μ) hdiff_ν) le_rfl
      _ = R + ENNReal.ofReal (3 * δ) := by
          have h3 : ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ = ENNReal.ofReal (3 * δ) := by
            rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by linarith) hδ.le]
            congr 1; ring
          rw [← h3]; ac_rfl
  -- Lift `A` to a coupling `π` of `μ` and `ν` via fiber products
  let μa : ι → Measure X := fun a => μ.restrict (Td ⁻¹' {a})
  let νb : ι → Measure X := fun b => ν.restrict (T'd ⁻¹' {b})
  let coeff : ι × ι → ℝ≥0∞ := fun z => ENNReal.ofReal (A z) / (pwE z.1 * qwE z.2)
  let π : Measure (X × X) := ∑ z : ι × ι, coeff z • ((μa z.1).prod (νb z.2))
  have hA_zero_pw : ∀ a b, pwE a = 0 → A (a, b) = 0 := fun a b h0 => by
    have hsum0 : ∑ b' : ι, A (a, b') = 0 := by rw [hA_fst a]; simp [pw, h0]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hAnn (a, b')).mp hsum0 b (Finset.mem_univ b)
  have hA_zero_qw : ∀ a b, qwE b = 0 → A (a, b) = 0 := fun a b h0 => by
    have hsum0 : ∑ a' : ι, A (a', b) = 0 := by rw [hA_snd b]; simp [qw, h0]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hAnn (a', b)).mp hsum0 a (Finset.mem_univ a)
  have hcoeff_mul_qw : ∀ a b, coeff (a, b) * qwE b = ENNReal.ofReal (A (a, b)) / pwE a := fun a b => by
    by_cases hqb : qwE b = 0
    · simp [coeff, hqb, hA_zero_qw a b hqb]
    · have hq_top : qwE b ≠ ∞ := measure_ne_top ν _
      dsimp only [coeff]
      calc ENNReal.ofReal (A (a, b)) / (pwE a * qwE b) * qwE b
          = ENNReal.ofReal (A (a, b)) * (pwE a)⁻¹ * ((qwE b)⁻¹ * qwE b) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr hq_top) (Or.inl (measure_ne_top μ _))]; ring
        _ = ENNReal.ofReal (A (a, b)) / pwE a := by
            rw [ENNReal.inv_mul_cancel hqb hq_top, mul_one, ENNReal.div_eq_inv_mul, mul_comm]
  have hcoeff_mul_pw : ∀ a b, coeff (a, b) * pwE a = ENNReal.ofReal (A (a, b)) / qwE b := fun a b => by
    by_cases hpa : pwE a = 0
    · simp [coeff, hpa, hA_zero_pw a b hpa]
    · have hp_top : pwE a ≠ ∞ := measure_ne_top μ _
      dsimp only [coeff]
      calc ENNReal.ofReal (A (a, b)) / (pwE a * qwE b) * pwE a
          = ENNReal.ofReal (A (a, b)) * (qwE b)⁻¹ * ((pwE a)⁻¹ * pwE a) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr (measure_ne_top ν _)) (Or.inl hp_top)]; ring
        _ = ENNReal.ofReal (A (a, b)) / qwE b := by
            rw [ENNReal.inv_mul_cancel hpa hp_top, mul_one, ENNReal.div_eq_inv_mul, mul_comm]
  have hπ_fst : π.map Prod.fst = μ := by
    ext E hE
    rw [Measure.map_apply measurable_fst hE]
    simp only [π, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    have hpre : Prod.fst ⁻¹' E = E ×ˢ (Set.univ : Set X) := by ext ⟨x, y⟩; simp
    simp_rw [hpre, Measure.prod_prod]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ a : ι, ∑ b : ι, coeff (a, b) * (μa a E * νb b Set.univ) = μ (E ∩ Td ⁻¹' {a}) := fun a => by
      have hνb : ∀ b : ι, νb b Set.univ = qwE b := fun b => by
        simp [νb, qwE, Measure.restrict_apply MeasurableSet.univ]
      have hμa : μa a E = μ (E ∩ Td ⁻¹' {a}) := Measure.restrict_apply hE
      simp_rw [hνb, hμa, mul_comm (μ (E ∩ Td ⁻¹' {a})), ← mul_assoc, hcoeff_mul_qw, ENNReal.div_eq_inv_mul]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hsumA : ∑ b : ι, ENNReal.ofReal (A (a, b)) = pwE a := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => hAnn (a, b), hA_fst a]
        exact ENNReal.ofReal_toReal (measure_ne_top μ _)
      rw [hsumA]
      by_cases hpa : pwE a = 0
      · have hzero : μ (E ∩ Td ⁻¹' {a}) = 0 :=
          le_antisymm ((measure_mono Set.inter_subset_right).trans hpa.le) zero_le
        simp [hzero]
      · rw [ENNReal.inv_mul_cancel hpa (measure_ne_top μ _), one_mul]
    simp_rw [hterm]
    exact hpart_μ E hE
  have hπ_snd : π.map Prod.snd = ν := by
    ext E hE
    rw [Measure.map_apply measurable_snd hE]
    simp only [π, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    have hpre : Prod.snd ⁻¹' E = (Set.univ : Set X) ×ˢ E := by ext ⟨x, y⟩; simp
    simp_rw [hpre, Measure.prod_prod]
    rw [Fintype.sum_prod_type_right]
    have hterm : ∀ b : ι, ∑ a : ι, coeff (a, b) * (μa a Set.univ * νb b E) = ν (E ∩ T'd ⁻¹' {b}) := fun b => by
      have hμa : ∀ a : ι, μa a Set.univ = pwE a := fun a => by
        simp [μa, pwE, Measure.restrict_apply MeasurableSet.univ]
      have hνb : νb b E = ν (E ∩ T'd ⁻¹' {b}) := Measure.restrict_apply hE
      simp_rw [hμa, hνb, ← mul_assoc, hcoeff_mul_pw, ENNReal.div_eq_inv_mul]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hsumA : ∑ a : ι, ENNReal.ofReal (A (a, b)) = qwE b := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hAnn (a, b), hA_snd b]
        exact ENNReal.ofReal_toReal (measure_ne_top ν _)
      rw [hsumA]
      by_cases hqb : qwE b = 0
      · have hzero : ν (E ∩ T'd ⁻¹' {b}) = 0 :=
          le_antisymm ((measure_mono Set.inter_subset_right).trans hqb.le) zero_le
        simp [hzero]
      · rw [ENNReal.inv_mul_cancel hqb (measure_ne_top ν _), one_mul]
    simp_rw [hterm]
    exact hpart_ν E hE
  have hπ_prob : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have h1 : (π.map Prod.fst) Set.univ = μ Set.univ := by rw [hπ_fst]
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ (μ := μ)] at h1
    exact h1
  -- Bound the transport cost of `π`
  have hπ_cost : ∫⁻ w, edist w.1 w.2 ∂π ≤ ENNReal.ofReal δ + ENNReal.ofReal (∑ z, A z * c z) + ENNReal.ofReal δ := by
    have htri : ∀ w : X × X, edist w.1 w.2 ≤ edist w.1 (T w.1) + edist (T w.1) (T' w.2) + edist (T' w.2) w.2 :=
      fun w => by
        calc edist w.1 w.2 ≤ edist w.1 (T w.1) + edist (T w.1) w.2 := edist_triangle _ _ _
          _ ≤ edist w.1 (T w.1) + (edist (T w.1) (T' w.2) + edist (T' w.2) w.2) :=
              add_le_add le_rfl (edist_triangle _ _ _)
          _ = edist w.1 (T w.1) + edist (T w.1) (T' w.2) + edist (T' w.2) w.2 := (add_assoc _ _ _).symm
    have hm1 : Measurable (fun w : X × X => edist w.1 (T w.1)) :=
      (continuous_edist.measurable.comp (measurable_id.prodMk hT_m)).comp measurable_fst
    have hm2 : Measurable (fun w : X × X => edist (T w.1) (T' w.2)) :=
      continuous_edist.measurable.comp ((hT_m.comp measurable_fst).prodMk (hT'_m.comp measurable_snd))
    have hm3 : Measurable (fun w : X × X => edist (T' w.2) w.2) :=
      (continuous_edist.measurable.comp (hT'_m.prodMk measurable_id)).comp measurable_snd
    have h1 : ∫⁻ w, edist w.1 (T w.1) ∂π ≤ ENNReal.ofReal δ := by
      have hf1 : Measurable (fun x : X => edist x (T x)) :=
        continuous_edist.measurable.comp (measurable_id.prodMk hT_m)
      have hmap : ∫⁻ w, edist w.1 (T w.1) ∂π = ∫⁻ x, edist x (T x) ∂μ := by
        rw [← hπ_fst, lintegral_map hf1 measurable_fst]
      rw [hmap]; exact hT_err
    have h3 : ∫⁻ w, edist (T' w.2) w.2 ∂π ≤ ENNReal.ofReal δ := by
      have hf3 : Measurable (fun y : X => edist y (T' y)) :=
        continuous_edist.measurable.comp (measurable_id.prodMk hT'_m)
      have hmap : ∫⁻ w, edist (T' w.2) w.2 ∂π = ∫⁻ y, edist y (T' y) ∂ν := by
        have hcomm : (fun w : X × X => edist (T' w.2) w.2) = fun w => edist w.2 (T' w.2) :=
          funext fun w => edist_comm (T' w.2) w.2
        rw [hcomm, ← hπ_snd, lintegral_map hf3 measurable_snd]
      rw [hmap]; exact hT'_err
    have h2 : ∫⁻ w, edist (T w.1) (T' w.2) ∂π = ENNReal.ofReal (∑ z, A z * c z) := by
      simp only [π, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
      rw [ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (hAnn z) dist_nonneg]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
      have hae_x : ∀ᵐ x ∂μa a, T x = a.1 := by
        rw [ae_restrict_iff' (hTd_m (measurableSet_singleton a))]
        exact Eventually.of_forall fun x hx => congrArg Subtype.val hx
      have hae_y : ∀ᵐ y ∂νb b, T' y = b.1 := by
        rw [ae_restrict_iff' (hT'd_m (measurableSet_singleton b))]
        exact Eventually.of_forall fun y hy => congrArg Subtype.val hy
      have hae_prod : ∀ᵐ w ∂((μa a).prod (νb b)), edist (T w.1) (T' w.2) = edist a.1 b.1 := by
        have h1' : ∀ᵐ w ∂((μa a).prod (νb b)), T w.1 = a.1 := Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_x
        have h2' : ∀ᵐ w ∂((μa a).prod (νb b)), T' w.2 = b.1 := Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_y
        filter_upwards [h1', h2'] with w hw1 hw2
        rw [hw1, hw2]
      rw [lintegral_congr_ae hae_prod, lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod]
      have hμa_u : μa a Set.univ = pwE a := by simp [μa, pwE, Measure.restrict_apply MeasurableSet.univ]
      have hνb_u : νb b Set.univ = qwE b := by simp [νb, qwE, Measure.restrict_apply MeasurableSet.univ]
      rw [hμa_u, hνb_u, mul_comm (edist a.1 b.1), ← mul_assoc]
      have hprod_cancel : coeff (a, b) * (pwE a * qwE b) = ENNReal.ofReal (A (a, b)) := by
        by_cases hpa : pwE a = 0
        · simp [coeff, hpa, hA_zero_pw a b hpa]
        · by_cases hqb : qwE b = 0
          · simp [coeff, hqb, hA_zero_qw a b hqb]
          · dsimp only [coeff]
            exact ENNReal.div_mul_cancel (mul_ne_zero hpa hqb)
              (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top ν _))
      rw [hprod_cancel, edist_dist, ENNReal.ofReal_mul (hAnn (a, b))]
    calc ∫⁻ w, edist w.1 w.2 ∂π
        ≤ ∫⁻ w, (edist w.1 (T w.1) + edist (T w.1) (T' w.2) + edist (T' w.2) w.2) ∂π := lintegral_mono htri
      _ = (∫⁻ w, edist w.1 (T w.1) ∂π) + (∫⁻ w, edist (T w.1) (T' w.2) ∂π) + ∫⁻ w, edist (T' w.2) w.2 ∂π := by
          rw [lintegral_add_right _ hm3, lintegral_add_right _ hm2]
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (∑ z, A z * c z) + ENNReal.ofReal δ :=
          add_le_add (add_le_add h1 h2.le) h3
  have hw1_le : W1 μ ν ≤ ∫⁻ w, edist w.1 w.2 ∂π := by
    unfold W1 RWPI.SqrtLasso.transportCost
    exact iInf₂_le π ⟨hπ_prob, hπ_fst, hπ_snd⟩
  calc W1 μ ν
      ≤ ∫⁻ w, edist w.1 w.2 ∂π := hw1_le
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (∑ z, A z * c z) + ENNReal.ofReal δ := hπ_cost
    _ ≤ ENNReal.ofReal δ + (R + ENNReal.ofReal (3 * δ)) + ENNReal.ofReal δ :=
        add_le_add (add_le_add le_rfl hAcost_R) le_rfl
    _ = R + ENNReal.ofReal ε := by
        have h5 : ENNReal.ofReal δ + ENNReal.ofReal (3 * δ) + ENNReal.ofReal δ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hδ.le (by linarith), ← ENNReal.ofReal_add (by linarith) hδ.le]
          congr 1; dsimp only [δ]; ring
        calc ENNReal.ofReal δ + (R + ENNReal.ofReal (3 * δ)) + ENNReal.ofReal δ
            = R + (ENNReal.ofReal δ + ENNReal.ofReal (3 * δ) + ENNReal.ofReal δ) := by ac_rfl
          _ = R + ENNReal.ofReal ε := by rw [h5]

end LipBernoulliKR

open LipBernoulli.MultiUtility

theorem solution {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (p q : Measure X) (hp : p ∈ Delta1 X) (hq : q ∈ Delta1 X) :
    W1 p q = ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
      ENNReal.ofReal |∫ x, f x ∂p - ∫ x, f x ∂q| := by
  by_cases hne : Nonempty X
  · have : Nonempty X := hne
    refine le_antisymm ?_ (LipBernoulliKR.dual_le_w1 hp hq)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    simpa [ENNReal.ofReal_coe_nnreal] using LipBernoulliKR.w1_le_dual_add hp hq hε_pos
  · have : IsEmpty X := not_nonempty_iff.mp hne
    have : IsProbabilityMeasure p := hp.1
    have h0 : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    have h1 : p Set.univ = 1 := measure_univ
    rw [h0, measure_empty] at h1
    exact False.elim (zero_ne_one h1)
