-- Prove2me | solution 1 for EthierKurtz.twoType_driver_coupling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:00:36.240996+00:00
-- url     : https://prove2.me/submissions/6784ba5a-38f2-4809-8853-c1a6434c00a0

import Mathlib
import Theorems.hex_0f.hex_9e.Thm_EthierKurtz_kmt_strong_approximation
import Theorems.hex_fc.hex_19.Thm_DurrettProbability_donsker
import Theorems.hex_31.hex_03.Thm_ManyServerQED_Scheduling_weak_continuous_path_laws_control_norm_and_modulus
import Theorems.hex_e6.hex_62.Thm_Reiman84_QueueLength_weakConvD_of_fdd_and_modulus
import Theorems.hex_a6.hex_7a.Thm_ManyServerQED_Scheduling_unit_interval_coupling_lift

set_option autoImplicit false


/-! ## Part A -/
section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace K2b

/-- partial sums of a tuple indexed by `range k`. -/
noncomputable def psum (k : ℕ) (x : ↥(range k) → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ (range k).attach, if (i : ℕ) < j then x i else 0

lemma psum_eq (k : ℕ) (f : ℕ → ℝ) (j : ℕ) (hj : j ≤ k) :
    psum k (fun i => f i) j = ∑ i ∈ range j, f i := by
  unfold psum
  rw [Finset.sum_attach (range k) (fun i => if i < j then f i else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext i; simp; omega

lemma measurable_psum (k j : ℕ) : Measurable (fun x : ↥(range k) → ℝ => psum k x j) := by
  unfold psum
  refine Finset.measurable_sum _ (fun i _ => ?_)
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem kolmogorov_max {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hL2 : ∀ i, MemLp (ξ i) 2 P) (h0 : ∀ i, ∫ ω, ξ i ω ∂P = 0) (m : ℕ) {l : ℝ} (hl : 0 < l) :
    P {ω | ∃ k ≤ m, l ≤ |∑ i ∈ range k, ξ i ω|} ≤
      ENNReal.ofReal ((∑ i ∈ range m, ∫ ω, ξ i ω ^ 2 ∂P) / l ^ 2) := by
  classical
  set S : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ range k, ξ i ω with hS
  have hSm : ∀ k, Measurable (S k) := fun k => Finset.measurable_sum _ (fun i _ => hm i)
  have hSL2 : ∀ k, MemLp (S k) 2 P := fun k => memLp_finsetSum _ (fun i _ => hL2 i)
  set A : ℕ → Set Ω := fun k => {ω | l ≤ |S k ω|} ∩ ⋂ j ∈ range k, {ω | |S j ω| < l} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    (measurableSet_le measurable_const (hSm k).abs).inter
      (MeasurableSet.biInter (Finset.countable_toSet _)
        (fun j _ => measurableSet_lt (hSm j).abs measurable_const))
  -- the event is covered by the A k
  have hcover : {ω | ∃ k ≤ m, l ≤ |∑ i ∈ range k, ξ i ω|} ⊆ ⋃ k ∈ range (m + 1), A k := by
    intro ω ⟨k, hk, hkl⟩
    have hex : ∃ k, l ≤ |S k ω| := ⟨k, hkl⟩
    let k0 := Nat.find hex
    have hk0 : k0 ≤ k := Nat.find_min' hex hkl
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨k0, by omega, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq]
    intro j hj
    exact lt_of_not_ge (Nat.find_min hex hj)
  have hdisj : Set.PairwiseDisjoint (↑(range (m + 1))) A := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have := hj.2; simp only [Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq] at this
      exact absurd hi.1 (not_le.2 (this i h))
    · have := hi.2; simp only [Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq] at this
      exact absurd hj.1 (not_le.2 (this j h))
  -- key estimate for each k ≤ m
  have key : ∀ k ≤ m, l ^ 2 * (P (A k)).toReal ≤ ∫ ω, (A k).indicator (fun ω => S m ω ^ 2) ω ∂P := by
    intro k hk
    -- g = indicator A_k S_k, h = S_m - S_k
    set g : Ω → ℝ := (A k).indicator (S k)
    set h : Ω → ℝ := fun ω => S m ω - S k ω
    have hgL2 : MemLp g 2 P := (hSL2 k).indicator (hAm k)
    have hhL2 : MemLp h 2 P := (hSL2 m).sub (hSL2 k)
    have hind' : IndepFun g h P := by
      have hI := hind.indepFun_finset (range k) (Ico k m)
        (by rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega) hm
      let φ : (↥(range k) → ℝ) → ℝ := fun x =>
        ({x | l ≤ |psum k x k|} ∩ ⋂ j ∈ range k, {x | |psum k x j| < l}).indicator
          (fun x => psum k x k) x
      let ψ : (↥(Ico k m) → ℝ) → ℝ := fun y => ∑ i ∈ (Ico k m).attach, y i
      have hφ : Measurable φ := by
        refine Measurable.indicator (measurable_psum k k) ?_
        exact (measurableSet_le measurable_const (measurable_psum k k).abs).inter
          (MeasurableSet.biInter (Finset.countable_toSet _)
            (fun j _ => measurableSet_lt (measurable_psum k j).abs measurable_const))
      have hψ : Measurable ψ := Finset.measurable_sum _ (fun i _ => measurable_pi_apply _)
      have h1 : g = φ ∘ (fun ω (i : ↥(range k)) => ξ i ω) := by
        funext ω
        have e : ∀ j ≤ k, psum k (fun i => ξ i ω) j = S j ω :=
          fun j hj => psum_eq k (fun i => ξ i ω) j hj
        have hiff : (fun (i : ↥(range k)) => ξ i ω) ∈
            ({x | l ≤ |psum k x k|} ∩ ⋂ j ∈ range k, {x | |psum k x j| < l}) ↔ ω ∈ A k := by
          simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by rw [← e k le_rfl]; exact h1, fun j hj => by rw [← e j hj.le]; exact h2 j hj⟩
          · rintro ⟨h1, h2⟩
            exact ⟨by rw [e k le_rfl]; exact h1, fun j hj => by rw [e j hj.le]; exact h2 j hj⟩
        simp only [Function.comp, φ, g]
        by_cases hω : ω ∈ A k
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.2 hω)]
          exact (e k le_rfl).symm
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h => hω (hiff.1 h))]
      have h2 : h = ψ ∘ (fun ω (i : ↥(Ico k m)) => ξ i ω) := by
        funext ω
        simp only [Function.comp, ψ, h, S]
        rw [Finset.sum_attach (Ico k m) (fun i => ξ i ω), Finset.sum_Ico_eq_sub _ hk]
      rw [h1, h2]
      exact hI.comp hφ hψ
    have hEh : ∫ ω, h ω ∂P = 0 := by
      simp only [h]
      rw [integral_sub ((hSL2 m).integrable one_le_two) ((hSL2 k).integrable one_le_two)]
      simp only [S]
      rw [integral_finset_sum _ (fun i _ => (hL2 i).integrable one_le_two),
        integral_finset_sum _ (fun i _ => (hL2 i).integrable one_le_two)]
      simp [h0]
    have hgh : ∫ ω, g ω * h ω ∂P = 0 := by
      have := hind'.integral_mul_eq_mul_integral hgL2.aestronglyMeasurable
        hhL2.aestronglyMeasurable
      simp only [Pi.mul_apply] at this
      rw [this, hEh, mul_zero]
    have hpt : ∀ ω, l ^ 2 * (A k).indicator 1 ω ≤
        (A k).indicator (fun ω => S m ω ^ 2) ω - 2 * (g ω * h ω) := by
      intro ω
      by_cases hω : ω ∈ A k
      · simp only [g, h, Set.indicator_of_mem hω, Pi.one_apply, mul_one]
        have h1 : l ≤ |S k ω| := hω.1
        have h2 : l ^ 2 ≤ S k ω ^ 2 := by
          have := pow_le_pow_left₀ hl.le h1 2
          rwa [sq_abs] at this
        nlinarith [sq_nonneg (S m ω - S k ω)]
      · simp [g, Set.indicator_of_notMem hω]
    have hint1 : Integrable (fun ω => (A k).indicator (fun ω => S m ω ^ 2) ω) P :=
      (hSL2 m).integrable_sq.indicator (hAm k)
    have hint2 : Integrable (fun ω => g ω * h ω) P := hgL2.integrable_mul hhL2
    have hint0 : Integrable (fun ω => l ^ 2 * (A k).indicator 1 ω) P :=
      ((integrable_const (1 : ℝ)).indicator (hAm k)).const_mul _
    have := integral_mono hint0 (hint1.sub (hint2.const_mul 2)) hpt
    have e2 : ∫ ω, ((fun ω => (A k).indicator (fun ω => S m ω ^ 2) ω) -
        fun ω => 2 * (g ω * h ω)) ω ∂P = ∫ ω, (A k).indicator (fun ω => S m ω ^ 2) ω ∂P := by
      simp only [Pi.sub_apply]
      rw [integral_sub hint1 (hint2.const_mul 2), integral_const_mul, hgh, mul_zero, sub_zero]
    rw [e2, integral_const_mul, integral_indicator_one (hAm k)] at this
    simpa [Measure.real] using this
  -- assemble
  have hsumA : l ^ 2 * ∑ k ∈ range (m + 1), (P (A k)).toReal ≤ ∫ ω, S m ω ^ 2 ∂P := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ range (m + 1), l ^ 2 * (P (A k)).toReal
        ≤ ∑ k ∈ range (m + 1), ∫ ω, (A k).indicator (fun ω => S m ω ^ 2) ω ∂P :=
          Finset.sum_le_sum (fun k hk => key k (by simp at hk; omega))
      _ = ∫ ω, (⋃ k ∈ range (m + 1), A k).indicator (fun ω => S m ω ^ 2) ω ∂P := by
          rw [← integral_finset_sum _ (fun k _ => (hSL2 m).integrable_sq.indicator (hAm k))]
          congr 1; funext ω
          rw [Finset.indicator_biUnion _ _ hdisj]
      _ ≤ ∫ ω, S m ω ^ 2 ∂P := by
          refine integral_mono ((hSL2 m).integrable_sq.indicator
            (Finset.measurableSet_biUnion _ (fun k _ => hAm k))) (hSL2 m).integrable_sq ?_
          intro ω
          exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) ω
  have hvar : ∫ ω, S m ω ^ 2 ∂P = ∑ i ∈ range m, ∫ ω, ξ i ω ^ 2 ∂P := by
    have hS0 : ∫ ω, S m ω ∂P = 0 := by
      simp only [S]
      rw [integral_finset_sum _ (fun i _ => (hL2 i).integrable one_le_two)]
      simp [h0]
    have e1 : S m = ∑ i ∈ range m, ξ i := by funext ω; simp [S, Finset.sum_apply]
    have hv := IndepFun.variance_sum (μ := P) (X := ξ) (s := range m) (fun i _ => hL2 i)
      (fun i _ j _ hij => hind.indepFun hij)
    rw [← e1, variance_of_integral_eq_zero (hSm m).aemeasurable hS0] at hv
    rw [hv]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact variance_of_integral_eq_zero (hm i).aemeasurable (h0 i)
  calc P {ω | ∃ k ≤ m, l ≤ |∑ i ∈ range k, ξ i ω|} ≤ P (⋃ k ∈ range (m + 1), A k) :=
        measure_mono hcover
    _ ≤ ∑ k ∈ range (m + 1), P (A k) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (∑ k ∈ range (m + 1), (P (A k)).toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ (by positivity), ← hvar, mul_comm]
        exact hsumA

end K2b

end


/-! ## Part B -/
section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace K2b

theorem bm_base : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
    IsProbabilityMeasure P ∧ IsBrownianReal B P ∧ (∀ t, Measurable (B t)) ∧
    (∀ ω, Continuous (fun t => B t ω)) := by
  obtain ⟨Q, -, -, hB, -⟩ := EthierKurtz.kmt_strong_approximation
    (⟨Measure.dirac 0, inferInstance⟩) ⟨1, one_pos, fun a _ => integrable_dirac (by simp)⟩
  refine ⟨_, inferInstance, (Q : Measure _),
    fun t (z : (ℕ → ℝ) × {b : ℝ≥0 → ℝ // Continuous b}) => z.2.val t, inferInstance, hB, ?_, ?_⟩
  · intro t
    exact (measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd)
  · intro z; exact z.2.2

/-- dyadic time -/
noncomputable def dy (L i : ℕ) : ℝ≥0 := (i : ℝ≥0) / 2 ^ L

lemma dy_coe (L i : ℕ) : ((dy L i : ℝ≥0) : ℝ) = (i : ℝ) / 2 ^ L := by simp [dy]

lemma dy_zero (L : ℕ) : dy L 0 = 0 := by simp [dy]

lemma dy_two_mul (L i : ℕ) : dy (L + 1) (2 * i) = dy L i := by
  apply NNReal.eq; rw [dy_coe, dy_coe]; push_cast; rw [pow_succ]; field_simp

lemma dy_mono (L : ℕ) : Monotone (dy L) := by
  intro a b h; apply NNReal.coe_le_coe.1; rw [dy_coe, dy_coe]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- Kolmogorov bound for the maximum of a Brownian motion on a dyadic grid. -/
lemma bm_grid_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (L j : ℕ) {l : ℝ} (hl : 0 < l) :
    P {ω | ∃ i ≤ 2 ^ L * (j + 1), l ≤ |B (dy L i) ω - B 0 ω|} ≤
      ENNReal.ofReal ((j + 1) / l ^ 2) := by
  set ξ : ℕ → Ω → ℝ := fun r ω => B (dy L (r + 1)) ω - B (dy L r) ω with hξ
  have hind : iIndepFun ξ P := hB.hasIndepIncrements.nat (dy_mono L)
  have hm : ∀ r, Measurable (ξ r) := fun r => (hBm _).sub (hBm _)
  have hL2 : ∀ r, MemLp (ξ r) 2 P := fun r => hB.isGaussianProcess.hasGaussianLaw_sub.memLp_two
  have h0 : ∀ r, ∫ ω, ξ r ω ∂P = 0 := by
    intro r
    simp only [ξ]
    rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _), hB.integral_eval,
      hB.integral_eval, sub_zero]
  have hsq : ∀ r, ∫ ω, ξ r ω ^ 2 ∂P = 1 / 2 ^ L := by
    intro r
    rw [← variance_of_integral_eq_zero (hm r).aemeasurable (h0 r)]
    rw [show ξ r = B (dy L (r + 1)) - B (dy L r) from rfl,
      (hB.hasLaw_sub (dy L (r + 1)) (dy L r)).variance_eq, variance_id_gaussianReal]
    rw [coe_nndist, Real.dist_eq]
    simp only [NNReal.val_eq_coe]
    rw [dy_coe, dy_coe]
    rw [abs_of_nonneg (by rw [← sub_div]; apply div_nonneg <;> [push_cast; positivity] <;> linarith)]
    push_cast; ring
  have hk := kolmogorov_max ξ hm hind hL2 h0 (2 ^ L * (j + 1)) hl
  have htel : ∀ i ω, ∑ r ∈ range i, ξ r ω = B (dy L i) ω - B 0 ω := by
    intro i ω
    simp only [ξ]
    rw [Finset.sum_range_sub (fun r => B (dy L r) ω), dy_zero]
  simp only [htel, hsq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hk
  refine hk.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  push_cast
  field_simp

theorem bm_exists : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
    IsProbabilityMeasure P ∧ IsBrownianReal B P ∧ (∀ t, Measurable (B t)) ∧
    (∀ ω, Continuous (fun t => B t ω)) ∧
    (∀ ω, Tendsto (fun t : ℝ≥0 => Real.exp (-(t : ℝ)) * B t ω) atTop (𝓝 0)) := by
  obtain ⟨Ω, _, P, B, hP, hB, hBm, hBc⟩ := bm_base
  let f : Ω → ℝ≥0 → ℝ := fun ω s => Real.exp (-(s : ℝ)) * |B s ω|
  have hfm : ∀ s, Measurable (fun ω => f ω s) := fun s => measurable_const.mul (hBm s).abs
  have hfc : ∀ ω, Continuous (f ω) := fun ω =>
    (Real.continuous_exp.comp (NNReal.continuous_coe.neg)).mul (continuous_abs.comp (hBc ω))
  let G : Set Ω := ⋂ k : ℕ, ⋃ T : ℕ, ⋂ L : ℕ, ⋂ i : ℕ,
    {ω | T * 2 ^ L ≤ i → f ω (dy L i) ≤ 1 / (k + 1)}
  have hGm : MeasurableSet G := by
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun T =>
      MeasurableSet.iInter fun L => MeasurableSet.iInter fun i => ?_
    by_cases h : T * 2 ^ L ≤ i
    · simp only [h, forall_const]; exact measurableSet_le (hfm _) measurable_const
    · simp [h]
  -- decay on G
  have hdecay : ∀ ω ∈ G, Tendsto (fun t : ℝ≥0 => Real.exp (-(t : ℝ)) * B t ω) atTop (𝓝 0) := by
    intro ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hω' := Set.mem_iInter.1 hω k
    obtain ⟨T, hT⟩ := Set.mem_iUnion.1 hω'
    refine ⟨(T : ℝ≥0), fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine lt_of_le_of_lt ?_ hk
    -- approximate t by dyadics from above
    let s : ℕ → ℝ≥0 := fun L => dy L ⌈(2 : ℝ≥0) ^ L * t⌉₊
    have hs_le : ∀ L, f ω (s L) ≤ 1 / (k + 1) := by
      intro L
      have h1 := Set.mem_iInter.1 (Set.mem_iInter.1 hT L) ⌈(2 : ℝ≥0) ^ L * t⌉₊
      apply h1
      have : ((T * 2 ^ L : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ L * t := by
        calc ((T * 2 ^ L : ℕ) : ℝ≥0) = 2 ^ L * (T : ℝ≥0) := by push_cast; ring
          _ ≤ 2 ^ L * t := by gcongr
      exact_mod_cast this.trans (Nat.le_ceil _)
    have hs_tend : Tendsto s atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      have hlow : ∀ L, (t : ℝ) ≤ (s L : ℝ) := by
        intro L
        simp only [s, dy_coe]
        rw [le_div_iff₀ (by positivity)]
        have := Nat.le_ceil ((2 : ℝ≥0) ^ L * t)
        have h2 : ((2 : ℝ≥0) ^ L * t : ℝ≥0) ≤ (⌈(2 : ℝ≥0) ^ L * t⌉₊ : ℝ≥0) := this
        have h3 := NNReal.coe_le_coe.2 h2
        push_cast at h3; linarith
      have hup : ∀ L, (s L : ℝ) ≤ t + (1 / 2) ^ L := by
        intro L
        simp only [s, dy_coe]
        rw [div_le_iff₀ (by positivity)]
        have h2 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ≥0) ≤ (2 : ℝ≥0) ^ L * t)
        have h3 : ((⌈(2 : ℝ≥0) ^ L * t⌉₊ : ℝ≥0) : ℝ) < ((2 : ℝ≥0) ^ L * t + 1 : ℝ≥0) :=
          NNReal.coe_lt_coe.2 h2
        push_cast at h3
        have : ((t : ℝ) + (1 / 2) ^ L) * 2 ^ L = 2 ^ L * t + 1 := by
          rw [add_mul, one_div_pow, one_div, inv_mul_cancel₀ (by positivity)]; ring
        rw [this]; exact h3.le
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlow hup
      have : Tendsto (fun L : ℕ => (t : ℝ) + (1 / 2 : ℝ) ^ L) atTop (𝓝 ((t : ℝ) + 0)) :=
        tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      simpa using this
    have := le_of_tendsto ((hfc ω).tendsto t |>.comp hs_tend) (Eventually.of_forall hs_le)
    exact this
  -- G has full measure
  have hG : P Gᶜ = 0 := by
    let Bad : ℕ → ℕ → Set Ω := fun k T =>
      {ω | ∃ L i : ℕ, T * 2 ^ L ≤ i ∧ 1 / ((k : ℝ) + 1) < f ω (dy L i)}
    have hsub : Gᶜ ⊆ ⋃ k, ⋂ T, Bad k T := by
      intro ω hω
      simp only [G, Set.compl_iInter, Set.compl_iUnion, Set.mem_iUnion, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le, exists_prop] at hω
      obtain ⟨k, hk⟩ := hω
      refine Set.mem_iUnion.2 ⟨k, Set.mem_iInter.2 fun T => ?_⟩
      obtain ⟨L, i, h1, h2⟩ := hk T
      exact ⟨L, i, h1, h2⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
    set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
    have hεpos : 0 < ε := by positivity
    let E : ℕ → ℕ → Set Ω := fun j L =>
      {ω | ∃ i ≤ 2 ^ L * (j + 1), ε * Real.exp j ≤ |B (dy L i) ω - B 0 ω|}
    have hEmono : ∀ j, Monotone (E j) := by
      intro j
      refine monotone_nat_of_le_succ fun L => ?_
      rintro ω ⟨i, hi, h⟩
      refine ⟨2 * i, ?_, ?_⟩
      · rw [pow_succ]; nlinarith
      · rw [dy_two_mul]; exact h
    have hEj : ∀ j, P (⋃ L, E j L) ≤ ENNReal.ofReal (Real.exp (-(j : ℝ)) / ε ^ 2) := by
      intro j
      rw [(hEmono j).measure_iUnion]
      refine iSup_le fun L => ?_
      refine (bm_grid_bound hB hBm L j (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : (j : ℝ) + 1 ≤ Real.exp j := by
        have := Real.add_one_le_exp (j : ℝ); linarith
      rw [mul_pow, ← Real.exp_nat_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : Real.exp (-(j : ℝ)) * (ε ^ 2 * Real.exp ((2 : ℕ) * j)) = ε ^ 2 * Real.exp j := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (by positivity) |>.trans (le_of_eq (by ring))
    have hN : P {ω | B 0 ω ≠ 0} = 0 := by
      have := hB.eval_zero_ae_eq_zero
      rw [ae_iff] at this; simpa using this
    have hBad : ∀ T : ℕ, Bad k T ⊆ {ω | B 0 ω ≠ 0} ∪ ⋃ j, ⋃ L, E (j + T) L := by
      intro T ω ⟨L, i, h1, h2⟩
      by_cases h0 : B 0 ω ≠ 0
      · exact Or.inl h0
      right
      push_neg at h0
      set j' := ⌊(i : ℝ) / 2 ^ L⌋₊ with hj'
      have hTj : T ≤ j' := by
        apply Nat.le_floor
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast h1
      refine Set.mem_iUnion.2 ⟨j' - T, Set.mem_iUnion.2 ⟨L, i, ?_, ?_⟩⟩
      · rw [Nat.sub_add_cancel hTj]
        have h3 := Nat.lt_floor_add_one ((i : ℝ) / 2 ^ L)
        rw [div_lt_iff₀ (by positivity)] at h3
        have : (i : ℝ) < 2 ^ L * (j' + 1) := by rw [← hj'] at h3; linarith
        exact_mod_cast this.le
      · rw [Nat.sub_add_cancel hTj, h0, sub_zero]
        have h4 : (j' : ℝ) ≤ (i : ℝ) / 2 ^ L := Nat.floor_le (by positivity)
        simp only [f, dy_coe] at h2
        have h5 : ε * Real.exp ((i : ℝ) / 2 ^ L) < |B (dy L i) ω| := by
          rw [← hε] at h2
          have := mul_lt_mul_of_pos_right h2 (Real.exp_pos ((i : ℝ) / 2 ^ L))
          rwa [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, mul_one] at this
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) hεpos.le).trans h5.le
    have hbound : ∀ T : ℕ, P (⋂ T, Bad k T) ≤
        ENNReal.ofReal (Real.exp (-(T : ℝ)) / ε ^ 2 * (1 - Real.exp (-1))⁻¹) := by
      intro T
      have hsum : Summable (fun j : ℕ => Real.exp (-((j + T : ℕ) : ℝ)) / ε ^ 2) := by
        have : (fun j : ℕ => Real.exp (-((j + T : ℕ) : ℝ)) / ε ^ 2) =
            fun j : ℕ => (Real.exp (-(T : ℝ)) / ε ^ 2) * Real.exp (-1) ^ j := by
          funext j; rw [← Real.exp_nat_mul]; push_cast
          rw [show -((j : ℝ) + T) = -(T : ℝ) + (j * -1) by ring, Real.exp_add]; ring
        rw [this]
        exact (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.2 (by norm_num))).mul_left _
      calc P (⋂ T, Bad k T) ≤ P (Bad k T) := measure_mono (Set.iInter_subset _ T)
        _ ≤ P ({ω | B 0 ω ≠ 0} ∪ ⋃ j, ⋃ L, E (j + T) L) := measure_mono (hBad T)
        _ ≤ P {ω | B 0 ω ≠ 0} + P (⋃ j, ⋃ L, E (j + T) L) := measure_union_le _ _
        _ ≤ 0 + ∑' j, P (⋃ L, E (j + T) L) := by rw [hN]; gcongr; exact measure_iUnion_le _
        _ ≤ 0 + ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((j + T : ℕ) : ℝ)) / ε ^ 2) := by
            gcongr with j; exact hEj (j + T)
        _ = ENNReal.ofReal (∑' j : ℕ, Real.exp (-((j + T : ℕ) : ℝ)) / ε ^ 2) := by
            rw [zero_add, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
        _ = _ := by
            congr 1
            have : (fun j : ℕ => Real.exp (-((j + T : ℕ) : ℝ)) / ε ^ 2) =
                fun j : ℕ => (Real.exp (-(T : ℝ)) / ε ^ 2) * Real.exp (-1) ^ j := by
              funext j; rw [← Real.exp_nat_mul]; push_cast
              rw [show -((j : ℝ) + T) = -(T : ℝ) + (j * -1) by ring, Real.exp_add]; ring
            rw [this, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
              (Real.exp_lt_one_iff.2 (by norm_num))]
    have hlim : Tendsto (fun T : ℕ =>
        ENNReal.ofReal (Real.exp (-(T : ℝ)) / ε ^ 2 * (1 - Real.exp (-1))⁻¹)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      have : Tendsto (fun T : ℕ => Real.exp (-(T : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
      simpa using (this.div_const (ε ^ 2)).mul_const ((1 - Real.exp (-1))⁻¹)
    exact le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]; exact hG
  refine ⟨Ω, inferInstance, P, fun t ω => G.indicator (fun ω => B t ω) ω, hP, ?_, ?_, ?_, ?_⟩
  · refine ⟨hB.toIsPreBrownianReal.congr fun t => ?_, ?_⟩
    · filter_upwards [hGae] with ω hω
      simp [Set.indicator_of_mem hω]
    · exact Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ G
        · simpa [Set.indicator_of_mem hω] using hBc ω
        · simp [Set.indicator_of_notMem hω, continuous_const]
  · intro t; exact (hBm t).indicator hGm
  · intro ω
    by_cases hω : ω ∈ G
    · simpa [Set.indicator_of_mem hω] using hBc ω
    · simp only [Set.indicator_of_notMem hω]; exact continuous_const
  · intro ω
    by_cases hω : ω ∈ G
    · simpa [Set.indicator_of_mem hω] using hdecay ω hω
    · simp [Set.indicator_of_notMem hω]

end K2b

end


/-! ## Part C -/
section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace K2b

/-- polygonal interpolation of the partial sums of `y`, using the first `m` steps. -/
noncomputable def poly (y : ℕ → ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  ∑ k ∈ range m, y k * max 0 (min 1 (v - k))

/-- the polygonal walk at real time `v`. -/
noncomputable def pw (y : ℕ → ℝ) (v : ℝ) : ℝ := poly y (⌊v⌋₊ + 1) v

lemma clamp_of_le {x : ℝ} (h : x ≤ 0) : max 0 (min 1 x) = 0 := by
  rw [max_eq_left]; exact (min_le_right _ _).trans h

lemma clamp_of_ge {x : ℝ} (h : 1 ≤ x) : max 0 (min 1 x) = 1 := by
  rw [min_eq_left h]; simp

lemma poly_eq_of_le (y : ℕ → ℝ) {m m' : ℕ} (hmm : m ≤ m') (v : ℝ) (hv : v ≤ m) :
    poly y m' v = poly y m v := by
  unfold poly
  rw [← Finset.sum_range_add_sum_Ico _ hmm]
  have : ∑ k ∈ Ico m m', y k * max 0 (min 1 (v - k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [clamp_of_le, mul_zero]
    have : (m : ℝ) ≤ k := by exact_mod_cast hk.1
    linarith
  rw [this, add_zero]

lemma poly_eq_poly (y : ℕ → ℝ) {m m' : ℕ} (v : ℝ) (hv : v ≤ m) (hv' : v ≤ m') :
    poly y m v = poly y m' v := by
  rcases le_total m m' with h | h
  · exact (poly_eq_of_le y h v hv).symm
  · exact poly_eq_of_le y h v hv'

lemma lt_floor_succ (v : ℝ) : v < ((⌊v⌋₊ + 1 : ℕ) : ℝ) := by
  push_cast; exact Nat.lt_floor_add_one v

lemma pw_eq_poly (y : ℕ → ℝ) {m : ℕ} (v : ℝ) (hv : v ≤ m) : pw y v = poly y m v :=
  poly_eq_poly y v (lt_floor_succ v).le hv

lemma continuous_poly (y : ℕ → ℝ) (m : ℕ) : Continuous (poly y m) := by
  unfold poly; fun_prop

lemma continuous_pw (y : ℕ → ℝ) : Continuous (pw y) := by
  rw [continuous_iff_continuousAt]
  intro v0
  have h : pw y =ᶠ[𝓝 v0] poly y (⌊v0⌋₊ + 1) := by
    filter_upwards [Iio_mem_nhds (lt_floor_succ v0)] with v hv
    exact pw_eq_poly y v (le_of_lt hv)
  exact ((continuous_poly y _).continuousAt).congr h.symm

lemma pw_nat (y : ℕ → ℝ) (i : ℕ) : pw y i = ∑ k ∈ range i, y k := by
  rw [pw_eq_poly y (m := i + 1) (i : ℝ) (by push_cast; linarith)]
  unfold poly
  rw [Finset.sum_range_succ, sub_self, clamp_of_le le_rfl, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [clamp_of_ge, mul_one]
  have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hk
  linarith

lemma pw_of_nonpos (y : ℕ → ℝ) {v : ℝ} (hv : v ≤ 0) : pw y v = 0 := by
  rw [pw_eq_poly y (m := 0) v (by simpa using hv)]
  simp [poly]

lemma pw_val (y : ℕ → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    pw y v = ∑ k ∈ range ⌊v⌋₊, y k + (v - ⌊v⌋₊) * y ⌊v⌋₊ := by
  unfold pw poly
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [clamp_of_ge, mul_one]
    have h1 : (k : ℝ) + 1 ≤ ⌊v⌋₊ := by exact_mod_cast hk
    have h2 : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le hv
    linarith
  · have h2 : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le hv
    have h3 : v < ⌊v⌋₊ + 1 := Nat.lt_floor_add_one v
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

lemma pw_sub_floor (y : ℕ → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    |pw y v - pw y ⌊v⌋₊| ≤ |y ⌊v⌋₊| := by
  rw [pw_val y hv, pw_nat]
  have h2 : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le hv
  have h3 : v < ⌊v⌋₊ + 1 := Nat.lt_floor_add_one v
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-- the polygonal walk is bounded by the partial sums at the neighbouring integers. -/
lemma pw_bound (y : ℕ → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ∃ k ≤ ⌊v⌋₊ + 1, |pw y v| ≤ |∑ i ∈ range k, y i| := by
  set j := ⌊v⌋₊
  have h2 : (j : ℝ) ≤ v := Nat.floor_le hv
  have h3 : v < j + 1 := Nat.lt_floor_add_one v
  have e : pw y v = (1 - (v - j)) * ∑ i ∈ range j, y i + (v - j) * ∑ i ∈ range (j + 1), y i := by
    rw [pw_val y hv, Finset.sum_range_succ]; ring
  rcases le_total (|∑ i ∈ range j, y i|) (|∑ i ∈ range (j + 1), y i|) with h | h
  · refine ⟨j + 1, le_rfl, ?_⟩
    rw [e]
    calc |(1 - (v - j)) * ∑ i ∈ range j, y i + (v - j) * ∑ i ∈ range (j + 1), y i|
        ≤ (1 - (v - j)) * |∑ i ∈ range j, y i| + (v - j) * |∑ i ∈ range (j + 1), y i| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - (v - j)),
            abs_of_nonneg (by linarith : (0:ℝ) ≤ v - j)]
      _ ≤ _ := by nlinarith
  · refine ⟨j, by omega, ?_⟩
    rw [e]
    calc |(1 - (v - j)) * ∑ i ∈ range j, y i + (v - j) * ∑ i ∈ range (j + 1), y i|
        ≤ (1 - (v - j)) * |∑ i ∈ range j, y i| + (v - j) * |∑ i ∈ range (j + 1), y i| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - (v - j)),
            abs_of_nonneg (by linarith : (0:ℝ) ≤ v - j)]
      _ ≤ _ := by nlinarith

lemma measurable_poly {Ω : Type*} [MeasurableSpace Ω] (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k))
    (m : ℕ) (v : ℝ) : Measurable (fun ω => poly (fun k => y k ω) m v) := by
  unfold poly
  exact Finset.measurable_sum _ fun k _ => (hy k).mul_const _

lemma measurable_pw {Ω : Type*} [MeasurableSpace Ω] (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k))
    (v : ℝ) : Measurable (fun ω => pw (fun k => y k ω) v) :=
  measurable_poly y hy _ v

/-- the scale `N = n + 1`. -/
noncomputable def NN (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)

lemma NN_pos (n : ℕ) : 0 < NN n := by unfold NN; positivity

lemma NN_ge_one (n : ℕ) : 1 ≤ NN n := by unfold NN; push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]

/-- the K-dimensional scaled polygonal walk. -/
noncomputable def walkK {K : ℕ} {Ω : Type*} (Y : ℕ → Ω → Fin K → ℝ) (n : ℕ) (ω : Ω) (u : ℝ) :
    Fin K → ℝ :=
  fun a => pw (fun k => Y k ω a) (NN n ^ 2 * u) / NN n

lemma walkK_grid {K : ℕ} {Ω : Type*} (Y : ℕ → Ω → Fin K → ℝ) (n : ℕ) (ω : Ω) (i : ℕ) (a : Fin K) :
    walkK Y n ω (i / NN n ^ 2) a = (∑ k ∈ range i, Y k ω a) / NN n := by
  unfold walkK
  rw [mul_div_cancel₀ _ (by have := NN_pos n; positivity), pw_nat]

lemma continuous_walkK {K : ℕ} {Ω : Type*} (Y : ℕ → Ω → Fin K → ℝ) (n : ℕ) (ω : Ω) :
    Continuous (walkK Y n ω) := by
  unfold walkK
  refine continuous_pi fun a => ?_
  exact ((continuous_pw _).comp (continuous_const.mul continuous_id)).div_const _

end K2b

end


/-! ## Part D -/
section
open MeasureTheory ProbabilityTheory Filter Finset Complex
open scoped NNReal ENNReal Topology

namespace K2b

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hpb : ‖∏ j ∈ s, b j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hai := ha i (Finset.mem_insert_self i s)
    calc ‖a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j‖
        = ‖a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j‖ := by
          congr 1; ring
      _ ≤ ‖a i‖ * ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ + ‖a i - b i‖ * ‖∏ j ∈ s, b j‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 1 * ∑ j ∈ s, ‖a j - b j‖ + ‖a i - b i‖ * 1 := by
          gcongr
      _ = _ := by ring

lemma taylor_dir {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hL2 : MemLp X 2 P) (h0 : ∫ ω, X ω ∂P = 0) {s : ℝ}
    (h1 : ∫ ω, X ω ^ 2 ∂P = s) :
    (fun t : ℝ => charFun (P.map X) t - (1 - s * t ^ 2 / 2)) =o[𝓝 0] fun t => t ^ 2 := by
  have hs0 : 0 ≤ s := h1 ▸ integral_nonneg (fun ω => sq_nonneg (X ω))
  rcases hs0.lt_or_eq with spos | hs
  · set r := Real.sqrt s with hr
    have rpos : 0 < r := Real.sqrt_pos.2 spos
    let X' : Ω → ℝ := fun ω => r⁻¹ * X ω
    have hX' : Measurable X' := measurable_const.mul hX
    have h0' : P[X'] = 0 := by
      simp only [X']; rw [integral_const_mul, h0, mul_zero]
    have h1' : P[X' ^ 2] = 1 := by
      simp only [X', Pi.pow_apply]
      have : (fun ω => (r⁻¹ * X ω) ^ 2) = fun ω => (r ^ 2)⁻¹ * X ω ^ 2 := by
        funext ω; rw [mul_pow, inv_pow]
      rw [this, integral_const_mul, h1, hr, Real.sq_sqrt spos.le, inv_mul_cancel₀ spos.ne']
    have ht := taylor_charFun_two hX'.aemeasurable h0' h1'
    have hmap : ∀ t, charFun (P.map X) t = charFun (P.map X') (r * t) := by
      intro t
      rw [← charFun_map_mul_comp hX'.aemeasurable]
      congr 2; funext ω; simp only [X']; field_simp
    have hrt : Tendsto (fun t : ℝ => r * t) (𝓝 0) (𝓝 0) := by
      have := ((continuous_mul_left r).tendsto 0)
      simpa using this
    have hc := ht.comp_tendsto hrt
    refine (hc.congr_left ?_).trans_isBigO ?_
    · intro t
      simp only [Function.comp, hmap]
      congr 2
      push_cast
      rw [mul_pow, ← Complex.ofReal_pow r, hr, Real.sq_sqrt spos.le]
    · refine Asymptotics.IsBigO.of_bound (r ^ 2) (Eventually.of_forall fun t => ?_)
      simp only [Function.comp, norm_pow, Real.norm_eq_abs, mul_pow, abs_mul, sq_abs]
      rw [abs_of_nonneg (sq_nonneg r), abs_of_nonneg (sq_nonneg t)]
  · subst hs
    have hX0 : X =ᵐ[P] 0 := by
      have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X ω))
        hL2.integrable_sq).1 h1
      filter_upwards [h2] with ω hω
      simpa using hω
    have : P.map X = Measure.dirac 0 := by
      rw [Measure.map_congr hX0]
      show Measure.map (fun _ => (0 : ℝ)) P = _
      rw [Measure.map_const]; simp
    rw [this]
    simp only [charFun_dirac, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      zero_mul, zero_div, sub_zero, sub_self]
    exact Asymptotics.isLittleO_zero _ _

lemma taylor_uniform {ι : Type*} (V : Finset ι) (φ : ι → ℝ → ℂ) (s : ι → ℝ)
    (h : ∀ v ∈ V, (fun t : ℝ => φ v t - (1 - s v * t ^ 2 / 2)) =o[𝓝 0] fun t => t ^ 2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ η > 0, ∀ v ∈ V, ∀ t : ℝ, |t| < η → ‖φ v t - (1 - s v * t ^ 2 / 2)‖ ≤ δ * t ^ 2 := by
  have : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v ∈ V, ‖φ v t - (1 - s v * t ^ 2 / 2)‖ ≤ δ * t ^ 2 := by
    rw [Filter.eventually_all_finset]
    intro v hv
    filter_upwards [(h v hv).def hδ] with t ht
    simpa [Real.norm_eq_abs, sq_abs] using ht
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 this
  exact ⟨η, hη, fun v hv t ht => hη' (by simpa using ht) v hv⟩

/-- `|e^{-x} - (1 - x)| ≤ x^2` for `0 ≤ x ≤ 1`, in complex form. -/
lemma norm_cexp_neg_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖cexp (-(x : ℂ)) - (1 - x)‖ ≤ x ^ 2 := by
  have : cexp (-(x : ℂ)) - (1 - x) = ((Real.exp (-x) - 1 - (-x) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs]
  have := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1)
  simpa using this

/-- Standardised i.i.d. steps. -/
structure IsStd {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → Fin K → ℝ) : Prop where
  meas : ∀ k, Measurable (Y k)
  indep : iIndepFun Y P
  ident : ∀ k, IdentDistrib (Y k) (Y 0) P P
  L2 : ∀ a, MemLp (fun ω => Y 0 ω a) 2 P
  mean : ∀ a, ∫ ω, Y 0 ω a ∂P = 0
  cov : ∀ a b, ∫ ω, Y 0 ω a * Y 0 ω b ∂P = if a = b then 1 else 0

/-- linear combination of coordinates. -/
noncomputable def lin {K : ℕ} (c : Fin K → ℝ) (y : Fin K → ℝ) : ℝ := ∑ a, c a * y a

lemma measurable_lin {K : ℕ} (c : Fin K → ℝ) : Measurable (lin c) := by
  unfold lin; exact Finset.measurable_sum _ fun a _ => measurable_const.mul (measurable_pi_apply a)

section std
variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → Fin K → ℝ}

lemma IsStd.memLp_lin (hY : IsStd P Y) (c : Fin K → ℝ) :
    MemLp (fun ω => lin c (Y 0 ω)) 2 P := by
  unfold lin
  exact memLp_finsetSum _ fun a _ => (hY.L2 a).const_mul (c a)

lemma IsStd.mean_lin (hY : IsStd P Y) (c : Fin K → ℝ) : ∫ ω, lin c (Y 0 ω) ∂P = 0 := by
  unfold lin
  rw [integral_finset_sum _ fun a _ => ((hY.L2 a).integrable one_le_two).const_mul (c a)]
  simp [integral_const_mul, hY.mean]

lemma IsStd.sq_lin (hY : IsStd P Y) (c : Fin K → ℝ) :
    ∫ ω, lin c (Y 0 ω) ^ 2 ∂P = ∑ a, c a ^ 2 := by
  unfold lin
  have e : ∀ ω, (∑ a, c a * Y 0 ω a) ^ 2 = ∑ a, ∑ b, (c a * c b) * (Y 0 ω a * Y 0 ω b) := by
    intro ω; rw [sq, Finset.sum_mul_sum]; congr 1; funext a; congr 1; funext b; ring
  simp_rw [e]
  rw [integral_finset_sum]
  swap
  · intro a _
    exact integrable_finset_sum _ fun b _ => ((hY.L2 a).integrable_mul (hY.L2 b)).const_mul _
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finset_sum]
  swap
  · intro b _
    exact ((hY.L2 a).integrable_mul (hY.L2 b)).const_mul _
  simp_rw [integral_const_mul, hY.cov]
  simp [sq]

/-- product formula for characteristic functions of independent linear combinations. -/
lemma IsStd.integral_cexp_sum (hY : IsStd P Y) (M : ℕ) (c : ℕ → Fin K → ℝ) (r : ℝ) :
    ∫ ω, cexp ((∑ k ∈ range M, r * lin (c k) (Y k ω) : ℝ) * I) ∂P =
      ∏ k ∈ range M, charFun (P.map (fun ω => lin (c k) (Y 0 ω))) r := by
  have hZ : iIndepFun (fun k ω => r * lin (c k) (Y k ω)) P :=
    hY.indep.comp (fun k y => r * lin (c k) y)
      (fun k => measurable_const.mul (measurable_lin (c k)))
  have hm : ∀ k, Measurable (fun ω => r * lin (c k) (Y k ω)) :=
    fun k => measurable_const.mul ((measurable_lin (c k)).comp (hY.meas k))
  have h1 := (hZ.restrict (range M)).charFun_map_fun_finsetSum_eq_prod
    (fun k _ => (hm k).aemeasurable)
  have h2 := congrFun h1 1
  rw [charFun_apply_real, integral_map (Finset.measurable_sum _ fun k _ => hm k).aemeasurable
    (by fun_prop)] at h2
  simp only [Complex.ofReal_one, one_mul, Finset.prod_apply] at h2
  rw [h2]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [charFun_map_mul_comp (f := fun ω => lin (c k) (Y k ω))
    ((measurable_lin (c k)).comp (hY.meas k)).aemeasurable, mul_one]
  congr 1
  exact ((hY.ident k).comp (measurable_lin (c k))).map_eq

end std

/-- grid count. -/
noncomputable def Kc (n : ℕ) (x : ℝ) : ℕ := ⌊NN n ^ 2 * x⌋₊

lemma Kc_mono (n : ℕ) : Monotone (Kc n) := fun a b h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left h (by have := NN_pos n; positivity))

lemma Kc_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : (Kc n x : ℝ) ≤ NN n ^ 2 * x :=
  Nat.floor_le (by have := NN_pos n; positivity)

lemma tendsto_Kc (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n => (Kc n x : ℝ) / NN n ^ 2) atTop (𝓝 x) := by
  have hN : Tendsto (fun n : ℕ => NN n) atTop atTop := by
    unfold NN; push_cast
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hN2 : Tendsto (fun n : ℕ => 1 / NN n ^ 2) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (two_ne_zero)).comp hN)
    simp only [one_div]; exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => x - 1 / NN n ^ 2)
    (h := fun _ => x) ?_ tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · simpa using tendsto_const_nhds.sub hN2
  · have hp : 0 < NN n ^ 2 := by have := NN_pos n; positivity
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    have := Nat.lt_floor_add_one (NN n ^ 2 * x)
    unfold Kc; linarith
  · have hp : 0 < NN n ^ 2 := by have := NN_pos n; positivity
    rw [div_le_iff₀ hp]; have := Kc_le n hx; linarith

end K2b

end


/-! ## Part E -/
section
open MeasureTheory ProbabilityTheory Filter Finset Complex
open scoped NNReal ENNReal Topology

namespace K2b

section
variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → Fin K → ℝ}

lemma tendsto_NN : Tendsto (fun n : ℕ => NN n) atTop atTop := by
  unfold NN; push_cast
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

lemma sum_ite_lt (M A : ℕ) (hA : A ≤ M) (f : ℕ → ℝ) :
    ∑ k ∈ range M, (if k < A then (1 : ℝ) else 0) * f k = ∑ k ∈ range A, f k := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem IsStd.charFun_grid (hY : IsStd P Y) {m : ℕ} (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j)
    (θ : Fin m → Fin K → ℝ) :
    Tendsto (fun n => ∫ ω, cexp ((∑ j, ∑ a, θ j a *
        ((∑ k ∈ range (Kc n (u j)), Y k ω a) / NN n) : ℝ) * I) ∂P) atTop
      (𝓝 (cexp (-(((∑ j, ∑ j', (∑ a, θ j a * θ j' a) * min (u j) (u j')) / 2 : ℝ) : ℂ)))) := by
  classical
  set Mn : ℕ → ℕ := fun n => ∑ j, Kc n (u j) with hMn
  set c : ℕ → ℕ → Fin K → ℝ := fun n k a => ∑ j, θ j a * if k < Kc n (u j) then 1 else 0
    with hc
  have hK : ∀ n j, Kc n (u j) ≤ Mn n := fun n j =>
    Finset.single_le_sum (f := fun j => Kc n (u j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  -- step 1: algebra
  have halg : ∀ n ω, (∑ j, ∑ a, θ j a * ((∑ k ∈ range (Kc n (u j)), Y k ω a) / NN n)) =
      ∑ k ∈ range (Mn n), (NN n)⁻¹ * lin (c n k) (Y k ω) := by
    intro n ω
    have e1 : ∀ j a, ∑ k ∈ range (Kc n (u j)), Y k ω a =
        ∑ k ∈ range (Mn n), (if k < Kc n (u j) then (1 : ℝ) else 0) * Y k ω a :=
      fun j a => (sum_ite_lt _ _ (hK n j) (fun k => Y k ω a)).symm
    simp_rw [e1]
    simp only [lin, hc, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  -- step 2: product
  have hprod : ∀ n, ∫ ω, cexp ((∑ j, ∑ a, θ j a *
        ((∑ k ∈ range (Kc n (u j)), Y k ω a) / NN n) : ℝ) * I) ∂P =
      ∏ k ∈ range (Mn n), charFun (P.map (fun ω => lin (c n k) (Y 0 ω))) (NN n)⁻¹ := by
    intro n
    simp_rw [halg]
    exact hY.integral_cexp_sum _ _ _
  -- step 3: finite set of directions
  set V : Finset (Fin K → ℝ) :=
    (Finset.univ : Finset (Finset (Fin m))).image (fun S a => ∑ j ∈ S, θ j a) with hV
  have hcV : ∀ n k, c n k ∈ V := by
    intro n k
    rw [hV, Finset.mem_image]
    refine ⟨Finset.univ.filter (fun j => k < Kc n (u j)), Finset.mem_univ _, ?_⟩
    funext a
    simp only [hc, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_filter]
  set sqn : (Fin K → ℝ) → ℝ := fun v => ∑ a, v a ^ 2 with hsq
  have hsq0 : ∀ v, 0 ≤ sqn v := fun v => Finset.sum_nonneg fun a _ => sq_nonneg _
  set Cs := ∑ v ∈ V, sqn v with hCs
  have hsqle : ∀ v ∈ V, sqn v ≤ Cs := fun v hv =>
    Finset.single_le_sum (f := sqn) (fun v _ => hsq0 v) hv
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun v _ => hsq0 v
  have htay : ∀ v ∈ V, (fun t : ℝ => charFun (P.map (fun ω => lin v (Y 0 ω))) t -
      (1 - sqn v * t ^ 2 / 2)) =o[𝓝 0] (fun t => t ^ 2) :=
    fun v _ => taylor_dir ((measurable_lin v).comp (hY.meas 0)) (hY.memLp_lin v)
      (hY.mean_lin v) (hY.sq_lin v)
  -- counting
  have hcount : ∀ n, ∑ k ∈ range (Mn n), sqn (c n k) =
      ∑ j, ∑ j', (∑ a, θ j a * θ j' a) * ((min (Kc n (u j)) (Kc n (u j')) : ℕ) : ℝ) := by
    intro n
    have e : ∀ k, sqn (c n k) = ∑ j, ∑ j', (∑ a, θ j a * θ j' a) *
        ((if k < Kc n (u j) then (1 : ℝ) else 0) * (if k < Kc n (u j') then (1 : ℝ) else 0)) := by
      intro k
      simp only [hsq, hc, pow_two, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have : ∀ k, (if k < Kc n (u j) then (1 : ℝ) else 0) * (if k < Kc n (u j') then (1 : ℝ) else 0)
        = (if k < min (Kc n (u j)) (Kc n (u j')) then (1 : ℝ) else 0) * 1 := by
      intro k
      by_cases h1 : k < Kc n (u j) <;> by_cases h2 : k < Kc n (u j') <;> simp [h1, h2, lt_min_iff]
    simp_rw [this]
    rw [sum_ite_lt _ _ ((min_le_left _ _).trans (hK n j))]
    simp
  -- the comparison product
  set b : ℕ → ℕ → ℂ := fun n k => cexp (-((sqn (c n k) / (2 * NN n ^ 2) : ℝ) : ℂ)) with hb
  set Q : ℝ := ∑ j, ∑ j', (∑ a, θ j a * θ j' a) * min (u j) (u j') with hQ
  have hblim : Tendsto (fun n => ∏ k ∈ range (Mn n), b n k) atTop
      (𝓝 (cexp (-((Q / 2 : ℝ) : ℂ)))) := by
    have e : ∀ n, ∏ k ∈ range (Mn n), b n k =
        cexp (-(((∑ k ∈ range (Mn n), sqn (c n k)) / (2 * NN n ^ 2) : ℝ) : ℂ)) := by
      intro n
      rw [hb, ← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    simp_rw [e, hcount]
    have hr : Tendsto (fun n => (∑ j, ∑ j', (∑ a, θ j a * θ j' a) *
        ((min (Kc n (u j)) (Kc n (u j')) : ℕ) : ℝ)) / (2 * NN n ^ 2)) atTop (𝓝 (Q / 2)) := by
      have e2 : ∀ n, (∑ j, ∑ j', (∑ a, θ j a * θ j' a) *
          ((min (Kc n (u j)) (Kc n (u j')) : ℕ) : ℝ)) / (2 * NN n ^ 2) =
          (∑ j, ∑ j', (∑ a, θ j a * θ j' a) * ((Kc n (min (u j) (u j')) : ℝ) / NN n ^ 2)) / 2 := by
        intro n
        have hp : NN n ^ 2 ≠ 0 := by have := NN_pos n; positivity
        rw [Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [(Kc_mono n).map_min]
        ring
      simp_rw [e2]
      refine Tendsto.div_const ?_ 2
      refine tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun j' _ => ?_
      exact (tendsto_Kc _ (le_min (hu j) (hu j'))).const_mul _
    have hc' : Continuous (fun x : ℝ => cexp (-(x : ℂ))) := by fun_prop
    exact (hc'.tendsto _).comp hr
  -- the difference tends to zero
  have hdiff : Tendsto (fun n => ∏ k ∈ range (Mn n),
      charFun (P.map (fun ω => lin (c n k) (Y 0 ω))) (NN n)⁻¹ - ∏ k ∈ range (Mn n), b n k)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set U : ℝ := ∑ j, u j with hU
    have hU0 : 0 ≤ U := Finset.sum_nonneg fun j _ => hu j
    set δ : ℝ := ε / (2 * (U + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨η, hη, hηb⟩ := taylor_uniform V (fun v t => charFun (P.map (fun ω => lin v (Y 0 ω))) t)
      sqn htay δ hδ0
    have hinv : Tendsto (fun n => (NN n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_NN
    have hinv2 : Tendsto (fun n => ((NN n)⁻¹) ^ 2) atTop (𝓝 0) := by simpa using hinv.pow 2
    have ev1 : ∀ᶠ n in atTop, (NN n)⁻¹ < η := hinv (Iio_mem_nhds hη)
    have ev2 : ∀ᶠ n in atTop, Cs * ((NN n)⁻¹) ^ 2 ≤ 1 := by
      have : Tendsto (fun n => Cs * ((NN n)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa using hinv2.const_mul Cs
      exact (this.eventually (ge_mem_nhds one_pos))
    have ev3 : ∀ᶠ n in atTop, U * Cs ^ 2 * ((NN n)⁻¹) ^ 2 < ε / 2 := by
      have : Tendsto (fun n => U * Cs ^ 2 * ((NN n)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa using hinv2.const_mul (U * Cs ^ 2)
      exact (this.eventually (gt_mem_nhds (by positivity)))
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (ev1.and (ev2.and ev3))
    refine ⟨N0, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN0 n hn
    rw [dist_zero_right]
    have hNpos : 0 < NN n := NN_pos n
    set t : ℝ := (NN n)⁻¹ with ht
    have ht0 : 0 < t := inv_pos.2 hNpos
    have hterm : ∀ k ∈ range (Mn n),
        ‖charFun (P.map (fun ω => lin (c n k) (Y 0 ω))) t - b n k‖ ≤ δ * t ^ 2 + (Cs * t ^ 2) ^ 2 := by
      intro k _
      have hv := hcV n k
      have ha := hηb (c n k) hv t (by rw [abs_of_pos ht0]; exact h1)
      have hx0 : 0 ≤ sqn (c n k) / (2 * NN n ^ 2) := by have := hsq0 (c n k); positivity
      have hxe : sqn (c n k) / (2 * NN n ^ 2) = sqn (c n k) * t ^ 2 / 2 := by
        rw [ht, inv_pow]; field_simp
      have hx1 : sqn (c n k) / (2 * NN n ^ 2) ≤ Cs * t ^ 2 := by
        rw [hxe]
        have := hsqle _ hv
        have : sqn (c n k) * t ^ 2 ≤ Cs * t ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg t)
        linarith [mul_nonneg (hsq0 (c n k)) (sq_nonneg t)]
      have hb' := norm_cexp_neg_sub_le hx0 (hx1.trans h2)
      have hX : (1 - (sqn (c n k) : ℂ) * (t : ℂ) ^ 2 / 2) =
          1 - ((sqn (c n k) / (2 * NN n ^ 2) : ℝ) : ℂ) := by
        rw [hxe]; push_cast; ring
      calc ‖charFun (P.map (fun ω => lin (c n k) (Y 0 ω))) t - b n k‖
          ≤ ‖charFun (P.map (fun ω => lin (c n k) (Y 0 ω))) t - (1 - sqn (c n k) * t ^ 2 / 2)‖ +
            ‖(1 - ((sqn (c n k) / (2 * NN n ^ 2) : ℝ) : ℂ)) - b n k‖ := by
            rw [← hX]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ * t ^ 2 + (Cs * t ^ 2) ^ 2 := by
            refine add_le_add ha ?_
            rw [norm_sub_rev]
            simp only [hb]
            exact hb'.trans (pow_le_pow_left₀ hx0 hx1 2)
    have hMn : (Mn n : ℝ) ≤ NN n ^ 2 * U := by
      simp only [hMn, hU]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => Kc_le n (hu j)
    have hna : ∀ k ∈ range (Mn n), ‖charFun (P.map (fun ω => lin (c n k) (Y 0 ω))) t‖ ≤ 1 := by
      intro k _
      have : IsProbabilityMeasure (P.map (fun ω => lin (c n k) (Y 0 ω))) :=
        Measure.isProbabilityMeasure_map ((measurable_lin (c n k)).comp (hY.meas 0)).aemeasurable
      exact norm_charFun_le_one _
    have hnb : ∀ k ∈ range (Mn n), ‖b n k‖ ≤ 1 := by
      intro k _
      rw [hb, Complex.norm_exp]
      simp only [neg_re, ofReal_re, Real.exp_le_one_iff, neg_nonpos]
      have := hsq0 (c n k); positivity
    calc ‖∏ k ∈ range (Mn n), charFun (P.map (fun ω => lin (c n k) (Y 0 ω))) t -
          ∏ k ∈ range (Mn n), b n k‖
        ≤ ∑ k ∈ range (Mn n), ‖charFun (P.map (fun ω => lin (c n k) (Y 0 ω))) t - b n k‖ :=
          norm_prod_sub_prod_le _ _ _ hna hnb
      _ ≤ ∑ k ∈ range (Mn n), (δ * t ^ 2 + (Cs * t ^ 2) ^ 2) := Finset.sum_le_sum hterm
      _ = (Mn n : ℝ) * (δ * t ^ 2 + (Cs * t ^ 2) ^ 2) := by simp; ring
      _ ≤ NN n ^ 2 * U * (δ * t ^ 2 + (Cs * t ^ 2) ^ 2) := by
          gcongr
      _ = U * δ + U * Cs ^ 2 * t ^ 2 := by
          rw [ht]; field_simp
      _ < ε := by
          have : U * δ ≤ ε / 2 := by
            rw [hδ, mul_div_assoc']
            rw [div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
          linarith
  -- combine
  have := hdiff.add hblim
  simp only [sub_add_cancel, zero_add] at this
  simp_rw [hprod]
  convert this using 3

end

end K2b

end


/-! ## Part F -/
section
open MeasureTheory ProbabilityTheory Filter Finset Complex
open scoped NNReal ENNReal Topology

namespace K2b

lemma bm_charFun {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K : ℕ} (W : Fin K → ℝ≥0 → Ω' → ℝ) (hW : ∀ a, IsBrownianReal (W a) P')
    (hWm : ∀ a t, Measurable (W a t))
    (hind : iIndepFun (fun a ω (t : ℝ≥0) => W a t ω) P')
    {m : ℕ} (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (θ : Fin m → Fin K → ℝ) :
    ∫ ω, cexp ((∑ j, ∑ a, θ j a * W a (u j).toNNReal ω : ℝ) * I) ∂P' =
      cexp (-(((∑ j, ∑ j', (∑ a, θ j a * θ j' a) * min (u j) (u j')) / 2 : ℝ) : ℂ)) := by
  classical
  set R : Fin K → Ω' → ℝ := fun a ω => ∑ j, θ j a * W a (u j).toNNReal ω with hR
  have hRm : ∀ a, Measurable (R a) := fun a =>
    Finset.measurable_sum _ fun j _ => measurable_const.mul (hWm a _)
  have hsum : ∀ ω, (∑ j, ∑ a, θ j a * W a (u j).toNNReal ω) = ∑ a, R a ω := by
    intro ω; rw [Finset.sum_comm]
  simp_rw [hsum]
  have hRind : iIndepFun R P' := by
    have := hind.comp (fun a (x : ℝ≥0 → ℝ) => ∑ j, θ j a * x (u j).toNNReal)
      (fun a => Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply _))
    exact this
  have h1 := (hRind.restrict (Finset.univ)).charFun_map_fun_finsetSum_eq_prod
    (fun a _ => (hRm a).aemeasurable)
  have h2 := congrFun h1 1
  rw [charFun_apply_real, integral_map (Finset.measurable_sum _ fun a _ => hRm a).aemeasurable
    (by fun_prop)] at h2
  simp only [Complex.ofReal_one, one_mul, Finset.prod_apply] at h2
  rw [h2]
  -- each factor is Gaussian
  have hfac : ∀ a, charFun (P'.map (R a)) 1 =
      cexp (-(((∑ j, ∑ j', θ j a * θ j' a * min (u j) (u j')) / 2 : ℝ) : ℂ)) := by
    intro a
    set Z : Fin m → Ω' → ℝ := fun j ω => θ j a * W a (u j).toNNReal ω with hZ
    have hZg : IsGaussianProcess Z P' := by
      have := ((hW a).isGaussianProcess.comp_right (fun j => (u j).toNNReal)).smul
        (fun j => θ j a)
      simpa [hZ, smul_eq_mul] using this
    have hG : HasGaussianLaw (R a) P' := by
      have := hZg.hasGaussianLaw_fun_sum (I := Finset.univ)
      simpa [hZ, hR] using this
    have hZL2 : ∀ j, MemLp (Z j) 2 P' := fun j => (hZg.hasGaussianLaw_eval j).memLp_two
    have hmean : P'[R a] = 0 := by
      simp only [hR]
      rw [integral_finset_sum _ fun j _ => ((hW a).integrable_eval _).const_mul _]
      simp [integral_const_mul, (hW a).integral_eval]
    have hvar : Var[R a; P'] = ∑ j, ∑ j', θ j a * θ j' a * min (u j) (u j') := by
      have e : R a = fun ω => ∑ j, Z j ω := rfl
      rw [e, variance_fun_sum hZL2]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      simp only [hZ]
      rw [covariance_const_mul_left, covariance_const_mul_right, (hW a).covariance_fun_eval]
      rw [NNReal.coe_min, Real.coe_toNNReal _ (hu j), Real.coe_toNNReal _ (hu j')]
      ring
    rw [hG.map_eq_gaussianReal, charFun_gaussianReal, hmean, hvar]
    have hv0 : 0 ≤ ∑ j, ∑ j', θ j a * θ j' a * min (u j) (u j') := by
      rw [← hvar]; exact variance_nonneg _ _
    rw [Real.coe_toNNReal _ hv0]
    congr 1
    push_cast; ring
  simp_rw [hfac]
  have hreal : ∑ a, -((∑ j, ∑ j', θ j a * θ j' a * min (u j) (u j')) / 2) =
      -((∑ j, ∑ j', (∑ a, θ j a * θ j' a) * min (u j) (u j')) / 2) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_mul]
  rw [← Complex.exp_sum]
  congr 1
  simp only [← Complex.ofReal_neg]
  rw [← Complex.ofReal_sum, hreal]

/-- flattening embedding into Euclidean space. -/
noncomputable def euc {m K : ℕ} (x : Fin m → Fin K → ℝ) : EuclideanSpace ℝ (Fin m × Fin K) :=
  WithLp.toLp 2 (fun p => x p.1 p.2)

lemma continuous_euc {m K : ℕ} : Continuous (euc (m := m) (K := K)) :=
  (PiLp.continuous_toLp 2 _).comp (by fun_prop)

lemma charFun_map_euc {m K : ℕ} {Ω₁ : Type*} [MeasurableSpace Ω₁] (Q : Measure Ω₁)
    (H : Ω₁ → Fin m → Fin K → ℝ) (hH : Measurable H) (t : EuclideanSpace ℝ (Fin m × Fin K)) :
    charFun (Q.map (euc ∘ H)) t = ∫ ω, cexp ((∑ j, ∑ a, t (j, a) * H ω j a : ℝ) * I) ∂Q := by
  rw [charFun_apply, integral_map (continuous_euc.measurable.comp hH).aemeasurable (by fun_prop)]
  congr 1; funext ω
  congr 3
  simp [euc, PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]

open BoundedContinuousFunction in
lemma levy_transfer {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m K : ℕ}
    (G : ℕ → Ω → Fin m → Fin K → ℝ) (G' : Ω' → Fin m → Fin K → ℝ)
    (hG : ∀ n, Measurable (G n)) (hG' : Measurable G')
    (hcf : ∀ θ : Fin m → Fin K → ℝ, Tendsto
      (fun n => ∫ ω, cexp ((∑ j, ∑ a, θ j a * G n ω j a : ℝ) * I) ∂P) atTop
      (𝓝 (∫ ω, cexp ((∑ j, ∑ a, θ j a * G' ω j a : ℝ) * I) ∂P')))
    (f : (Fin m → Fin K → ℝ) → ℝ) (hfc : Continuous f) (C : ℝ) (hfC : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∫ ω, f (G n ω) ∂P) atTop (𝓝 (∫ ω, f (G' ω) ∂P')) := by
  let es : EuclideanSpace ℝ (Fin m × Fin K) → (Fin m → Fin K → ℝ) := fun z j a => z (j, a)
  have hes : Continuous es := by
    refine continuous_pi fun j => continuous_pi fun a => ?_
    exact (PiLp.continuous_apply 2 _ (j, a))
  have hem : Measurable (euc (m := m) (K := K)) := continuous_euc.measurable
  let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m × Fin K)) := fun n =>
    ⟨P.map (euc ∘ G n), Measure.isProbabilityMeasure_map (hem.comp (hG n)).aemeasurable⟩
  let μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m × Fin K)) :=
    ⟨P'.map (euc ∘ G'), Measure.isProbabilityMeasure_map (hem.comp hG').aemeasurable⟩
  have hlim : Tendsto μs atTop (𝓝 μ) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    simp only [μs, μ, ProbabilityMeasure.coe_mk]
    rw [charFun_map_euc P' G' hG' t]
    simp_rw [charFun_map_euc P (G _) (hG _) t]
    exact hcf (fun j a => t (j, a))
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim
  let g : EuclideanSpace ℝ (Fin m × Fin K) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f ∘ es, hfc.comp hes⟩ (2 * C) (fun x y => by
      simp only [ContinuousMap.coe_mk, Function.comp, Real.dist_eq]
      have h1 := hfC (es x); have h2 := hfC (es y)
      calc |f (es x) - f (es y)| ≤ |f (es x)| + |f (es y)| := abs_sub _ _
        _ ≤ 2 * C := by linarith)
  have := hlim g
  simp only [μs, μ, ProbabilityMeasure.coe_mk] at this
  rw [integral_map (hem.comp hG').aemeasurable g.continuous.aestronglyMeasurable] at this
  simp_rw [integral_map (hem.comp (hG _)).aemeasurable g.continuous.aestronglyMeasurable] at this
  exact this

lemma norm_le_sum_sum {m K : ℕ} (x : Fin m → Fin K → ℝ) : ‖x‖ ≤ ∑ j, ∑ a, |x j a| := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun a _ => abs_nonneg _)).2 fun j => ?_
  refine ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _)).2
    fun a => ?_).trans (Finset.single_le_sum (f := fun j => ∑ a, |x j a|)
      (fun j _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ j))
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun a => |x j a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)

section
variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → Fin K → ℝ}

lemma IsStd.memLp_coord (hY : IsStd P Y) (k : ℕ) (a : Fin K) :
    MemLp (fun ω => Y k ω a) 2 P :=
  ((hY.ident k).comp (measurable_pi_apply a)).memLp_iff.2 (hY.L2 a)

lemma IsStd.integral_abs_coord (hY : IsStd P Y) (k : ℕ) (a : Fin K) :
    ∫ ω, |Y k ω a| ∂P = ∫ ω, |Y 0 ω a| ∂P := by
  have := ((hY.ident k).comp (measurable_pi_apply a)).comp measurable_abs
  exact this.integral_eq

lemma measurable_walkK (hY : IsStd P Y) (n : ℕ) (u : ℝ) :
    Measurable (fun ω => walkK Y n ω u) := by
  refine measurable_pi_lambda _ fun a => ?_
  unfold walkK
  exact (measurable_pw (fun k ω => Y k ω a) (fun k => (hY.meas k).eval) _).div_const _

theorem IsStd.fdd_walk (hY : IsStd P Y)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (W : Fin K → ℝ≥0 → Ω' → ℝ) (hW : ∀ a, IsBrownianReal (W a) P')
    (hWm : ∀ a t, Measurable (W a t))
    (hind : iIndepFun (fun a ω (t : ℝ≥0) => W a t ω) P')
    {m : ℕ} (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (f : (Fin m → Fin K → ℝ) → ℝ) (C : ℝ)
    (hfC : ∀ x, |f x| ≤ C) (L : ℝ≥0) (hfL : LipschitzWith L f) :
    Tendsto (fun n => ∫ ω, f (fun j => walkK Y n ω (u j)) ∂P) atTop
      (𝓝 (∫ ω, f (fun j a => W a (u j).toNNReal ω) ∂P')) := by
  set G : ℕ → Ω → Fin m → Fin K → ℝ :=
    fun n ω j a => (∑ k ∈ range (Kc n (u j)), Y k ω a) / NN n with hG
  have hGm : ∀ n, Measurable (G n) := fun n =>
    measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun a =>
      (Finset.measurable_sum _ fun k _ => (hY.meas k).eval).div_const _
  have hG'm : Measurable (fun ω j a => W a (u j).toNNReal ω) :=
    measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun a => hWm a _
  have h1 := levy_transfer G (fun ω j a => W a (u j).toNNReal ω) hGm hG'm
    (fun θ => by
      rw [bm_charFun W hW hWm hind u hu θ]
      exact hY.charFun_grid u hu θ) f hfL.continuous C hfC
  have hXm : ∀ n, Measurable (fun ω => fun j => walkK Y n ω (u j)) := fun n =>
    measurable_pi_lambda _ fun j => measurable_walkK hY n (u j)
  have hfm : Measurable f := hfL.continuous.measurable
  have hint : ∀ (H : Ω → Fin m → Fin K → ℝ), Measurable H → Integrable (fun ω => f (H ω)) P :=
    fun H hH => Integrable.of_bound (hfm.comp hH).aestronglyMeasurable C
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfC _)
  set A : ℝ := ∑ j : Fin m, ∑ a : Fin K, ∫ ω, |Y 0 ω a| ∂P with hA
  have hbound : ∀ n, ‖∫ ω, f (fun j => walkK Y n ω (u j)) ∂P - ∫ ω, f (G n ω) ∂P‖ ≤
      L * A / NN n := by
    intro n
    have hN := NN_pos n
    rw [← integral_sub (hint _ (hXm n)) (hint _ (hGm n)), Real.norm_eq_abs]
    have hpt : ∀ ω, |f (fun j => walkK Y n ω (u j)) - f (G n ω)| ≤
        L * (∑ j, ∑ a, |Y (Kc n (u j)) ω a| / NN n) := by
      intro ω
      have := hfL.dist_le_mul (fun j => walkK Y n ω (u j)) (G n ω)
      rw [Real.dist_eq, dist_eq_norm] at this
      refine this.trans (mul_le_mul_of_nonneg_left ((norm_le_sum_sum _).trans
        (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_)) L.2)
      simp only [Pi.sub_apply, walkK, hG, Kc]
      rw [← pw_nat, ← sub_div, abs_div, abs_of_pos hN]
      exact div_le_div_of_nonneg_right (pw_sub_floor _ (by have := hu j; positivity)) hN.le
    have hintb : Integrable (fun ω => L * (∑ j, ∑ a, |Y (Kc n (u j)) ω a| / NN n)) P :=
      (integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun a _ =>
        ((hY.memLp_coord _ a).integrable one_le_two).abs.div_const _).const_mul _
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun ω => abs_nonneg _) hintb (Eventually.of_forall hpt)).trans
      (le_of_eq ?_))
    rw [integral_const_mul, integral_finset_sum _ fun j _ => integrable_finset_sum _ fun a _ =>
      ((hY.memLp_coord _ a).integrable one_le_two).abs.div_const _]
    simp_rw [integral_finset_sum _ fun a _ =>
      ((hY.memLp_coord _ a).integrable one_le_two).abs.div_const _]
    simp_rw [integral_div, hY.integral_abs_coord]
    rw [hA, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div]
  have h2 : Tendsto (fun n => ∫ ω, f (fun j => walkK Y n ω (u j)) ∂P - ∫ ω, f (G n ω) ∂P)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm hbound ?_
    have := (tendsto_inv_atTop_zero.comp tendsto_NN).const_mul ((L : ℝ) * A)
    simpa [div_eq_mul_inv] using this
  have := h2.add h1
  simpa using this

end

end K2b

end


/-! ## Part G -/
section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace K2b

lemma exists_pos_le_all {K : ℕ} (f : Fin K → ℝ) (hf : ∀ a, 0 < f a) :
    ∃ δ > 0, ∀ a, δ ≤ f a := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; exact ⟨1, one_pos, fun a => a.elim0⟩
  · have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne f, ?_, fun a => Finset.inf'_le _ (Finset.mem_univ a)⟩
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' hne f
    rw [ha]; exact hf a

lemma walkK_eq_walkPath {K : ℕ} {Ω : Type*} (Y : ℕ → Ω → Fin K → ℝ) (n T : ℕ) (hT : 1 ≤ T)
    (ω : Ω) (a : Fin K) (t : Set.Icc (0 : ℝ) 1) :
    walkK Y n ω (T * t) a =
      Real.sqrt T * DurrettProbability.walkPath (fun k ω => Y k ω a) ((n + 1) ^ 2 * T) ω t := by
  have hN := NN_pos n
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  simp only [DurrettProbability.walkPath, DurrettProbability.walkInterp, ContinuousMap.coe_mk]
  unfold walkK
  have hm : (((n + 1) ^ 2 * T : ℕ) : ℝ) = NN n ^ 2 * T := by unfold NN; push_cast; ring
  rw [pw_eq_poly (m := (n + 1) ^ 2 * T)]
  · unfold poly
    rw [hm]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN.le]
    have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hTpos
    field_simp
  · rw [hm]
    have := t.2.2
    have : NN n ^ 2 * (T * (t : ℝ)) ≤ NN n ^ 2 * T := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [t.2.1]
    exact this

lemma exp_shift_eq (c : ℝ) (T j : ℕ) :
    c * Real.exp (-((j + T : ℕ) : ℝ)) = (c * Real.exp (-(T : ℝ))) * Real.exp (-1) ^ j := by
  rw [← Real.exp_nat_mul]; push_cast
  rw [show -((j : ℝ) + T) = -(T : ℝ) + (j * -1) by ring, Real.exp_add]; ring

lemma tsum_ofReal_exp (c : ℝ) (hc : 0 ≤ c) (T : ℕ) :
    ∑' j : ℕ, ENNReal.ofReal (c * Real.exp (-((j + T : ℕ) : ℝ))) =
      ENNReal.ofReal (c * Real.exp (-(T : ℝ)) * (1 - Real.exp (-1))⁻¹) := by
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hsum : Summable (fun j : ℕ => c * Real.exp (-((j + T : ℕ) : ℝ))) := by
    simp_rw [exp_shift_eq]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
  congr 1
  simp_rw [exp_shift_eq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

section
variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → Fin K → ℝ}

lemma IsStd.coord_indep (hY : IsStd P Y) (a : Fin K) : iIndepFun (fun k ω => Y k ω a) P :=
  hY.indep.comp (fun _ y => y a) (fun _ => measurable_pi_apply a)

lemma IsStd.coord_ident (hY : IsStd P Y) (a : Fin K) (k : ℕ) :
    IdentDistrib (fun ω => Y k ω a) (fun ω => Y 0 ω a) P P :=
  (hY.ident k).comp (measurable_pi_apply a)

lemma IsStd.coord_var (hY : IsStd P Y) (a : Fin K) : ∫ ω, Y 0 ω a ^ 2 ∂P = 1 := by
  have := hY.cov a a; simp only [if_pos rfl] at this; simpa [pow_two] using this

lemma IsStd.coord_var_k (hY : IsStd P Y) (a : Fin K) (k : ℕ) : ∫ ω, Y k ω a ^ 2 ∂P = 1 := by
  rw [← hY.coord_var a]
  exact ((hY.coord_ident a k).comp (measurable_id.pow_const 2)).integral_eq

lemma IsStd.coord_mean_k (hY : IsStd P Y) (a : Fin K) (k : ℕ) : ∫ ω, Y k ω a ∂P = 0 := by
  rw [← hY.mean a]; exact (hY.coord_ident a k).integral_eq

theorem IsStd.modulus_T (hY : IsStd P Y) (T : ℕ) (hT : 1 ≤ T) (ε η : ℝ) (hε : 0 < ε)
    (hη : 0 < η) :
    ∃ A > 0, ∃ δ > 0, ∀ᶠ n in atTop, P {ω | ∃ a, (∃ u ∈ Set.Icc (0:ℝ) T, A ≤ |walkK Y n ω u a|) ∨
      ∃ u ∈ Set.Icc (0:ℝ) T, ∃ v ∈ Set.Icc (0:ℝ) T, |u - v| ≤ δ ∧
        ε ≤ |walkK Y n ω u a - walkK Y n ω v a|} ≤ ENNReal.ofReal η := by
  obtain ⟨Ω', _, P', B, hP', hB, hBm, hBc, -⟩ := bm_exists
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hTpos
  set η' : ℝ := η / (K + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  have hdon : ∀ a : Fin K, ∃ A > 0, ∃ δ > 0, ∀ᶠ m in atTop,
      P {ω | A ≤ ‖DurrettProbability.walkPath (fun k ω => Y k ω a) m ω‖ ∨
        ∃ s t : Set.Icc (0:ℝ) 1, dist s t ≤ δ ∧ ε / Real.sqrt T ≤
          |DurrettProbability.walkPath (fun k ω => Y k ω a) m ω s -
            DurrettProbability.walkPath (fun k ω => Y k ω a) m ω t|} ≤ ENNReal.ofReal η' := by
    intro a
    have hD := DurrettProbability.donsker (P := P) (X := fun k ω => Y k ω a)
      (fun k => (hY.meas k).eval) (hY.coord_indep a) (hY.coord_ident a)
      (hY.L2 a).integrable_sq (hY.mean a) (hY.coord_var a) hB hBc
    exact ManyServerQED.Scheduling.weak_continuous_path_laws_control_norm_and_modulus _ _ hD
      (ε / Real.sqrt T) η' (by positivity) hη'0
  choose Aa hAa δa hδa hev using hdon
  obtain ⟨δ0, hδ0, hδ0le⟩ := exists_pos_le_all δa hδa
  refine ⟨Real.sqrt T * (∑ a, Aa a) + 1, by
    have := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => (hAa a).le); positivity,
    T * δ0, by positivity, ?_⟩
  have hm : Tendsto (fun n : ℕ => (n + 1) ^ 2 * T) atTop atTop := by
    refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_id
    simp only [id]
    calc n ≤ (n + 1) ^ 2 := by nlinarith
      _ ≤ (n + 1) ^ 2 * T := Nat.le_mul_of_pos_right _ hT
  have hall : ∀ᶠ n in atTop, ∀ a, P {ω | Aa a ≤
      ‖DurrettProbability.walkPath (fun k ω => Y k ω a) ((n + 1) ^ 2 * T) ω‖ ∨
        ∃ s t : Set.Icc (0:ℝ) 1, dist s t ≤ δa a ∧ ε / Real.sqrt T ≤
          |DurrettProbability.walkPath (fun k ω => Y k ω a) ((n + 1) ^ 2 * T) ω s -
            DurrettProbability.walkPath (fun k ω => Y k ω a) ((n + 1) ^ 2 * T) ω t|} ≤
        ENNReal.ofReal η' :=
    Filter.eventually_all.2 fun a => hm.eventually (hev a)
  filter_upwards [hall] with n hn
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le P _).trans
    ((Finset.sum_le_sum fun a _ => hn a).trans ?_))
  · intro ω hω
    obtain ⟨a, ha⟩ := hω
    refine Set.mem_iUnion.2 ⟨a, ?_⟩
    set wp := DurrettProbability.walkPath (fun k ω => Y k ω a) ((n + 1) ^ 2 * T) ω
    have hrel : ∀ u ∈ Set.Icc (0:ℝ) T, ∃ t : Set.Icc (0:ℝ) 1, (t : ℝ) = u / T ∧
        walkK Y n ω u a = Real.sqrt T * wp t := by
      intro u hu
      refine ⟨⟨u / T, div_nonneg hu.1 hTpos.le, (div_le_one hTpos).2 hu.2⟩, rfl, ?_⟩
      rw [← walkK_eq_walkPath Y n T hT ω a]
      congr 1; field_simp
    rcases ha with ⟨u, hu, hA⟩ | ⟨u, hu, v, hv, huv, hε'⟩
    · left
      obtain ⟨t, -, ht⟩ := hrel u hu
      rw [ht, abs_mul, abs_of_pos hsT] at hA
      have h1 : |wp t| ≤ ‖wp‖ := ContinuousMap.norm_coe_le_norm wp t
      have h2 : Real.sqrt T * Aa a ≤ Real.sqrt T * ∑ a, Aa a :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := Aa) (fun a _ => (hAa a).le)
          (Finset.mem_univ a)) hsT.le
      have h3 : Real.sqrt T * Aa a ≤ Real.sqrt T * ‖wp‖ := by nlinarith
      exact le_of_mul_le_mul_left h3 hsT
    · right
      obtain ⟨s, hs, hsu⟩ := hrel u hu
      obtain ⟨t, ht, htv⟩ := hrel v hv
      refine ⟨s, t, ?_, ?_⟩
      · rw [Subtype.dist_eq, Real.dist_eq, hs, ht, ← sub_div, abs_div, abs_of_pos hTpos,
          div_le_iff₀ hTpos]
        nlinarith [hδ0le a]
      · rw [hsu, htv, ← mul_sub, abs_mul, abs_of_pos hsT] at hε'
        rw [div_le_iff₀ hsT]; linarith
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hη', mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem IsStd.tail_bound (hY : IsStd P Y) (ε : ℝ) (hε : 0 < ε) (T n : ℕ) :
    P {ω | ∃ u : ℝ, (T : ℝ) ≤ u ∧ ∃ a, ε ≤ Real.exp (-u) * |walkK Y n ω u a|} ≤
      ENNReal.ofReal (K * ((2 / ε ^ 2) * Real.exp (-(T : ℝ)) * (1 - Real.exp (-1))⁻¹)) := by
  have hN := NN_pos n
  have hN1 := NN_ge_one n
  set E : Fin K → ℕ → Set Ω := fun a j =>
    {ω | ∃ k ≤ (n + 1) ^ 2 * (j + 1) + 1, ε * NN n * Real.exp j ≤ |∑ i ∈ range k, Y i ω a|}
    with hE
  have hEb : ∀ a j, P (E a j) ≤ ENNReal.ofReal ((2 / ε ^ 2) * Real.exp (-((j : ℕ) : ℝ))) := by
    intro a j
    have hk := kolmogorov_max (fun i ω => Y i ω a) (fun i => (hY.meas i).eval)
      (hY.coord_indep a) (fun i => hY.memLp_coord i a) (fun i => hY.coord_mean_k a i)
      ((n + 1) ^ 2 * (j + 1) + 1) (l := ε * NN n * Real.exp j) (by positivity)
    refine hk.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [hY.coord_var_k a, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hM : (((n + 1) ^ 2 * (j + 1) + 1 : ℕ) : ℝ) ≤ 2 * NN n ^ 2 * (j + 1) := by
      unfold NN; push_cast
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * (j + 1) := by
        have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
        have h2 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
        nlinarith
      linarith
    have hj : (j : ℝ) + 1 ≤ Real.exp j := by linarith [Real.add_one_le_exp (j : ℝ)]
    have hexp : Real.exp (-(j : ℝ)) * Real.exp j ^ 2 = Real.exp j := by
      rw [sq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [div_le_iff₀ (by positivity)]
    calc (((n + 1) ^ 2 * (j + 1) + 1 : ℕ) : ℝ) ≤ 2 * NN n ^ 2 * (j + 1) := hM
      _ ≤ 2 * NN n ^ 2 * Real.exp j := by gcongr
      _ = 2 / ε ^ 2 * Real.exp (-(j : ℝ)) * (ε * NN n * Real.exp j) ^ 2 := by
          have e2 : 2 / ε ^ 2 * Real.exp (-(j : ℝ)) * (ε * NN n * Real.exp j) ^ 2 =
              (2 / ε ^ 2 * ε ^ 2) * NN n ^ 2 * (Real.exp (-(j : ℝ)) * Real.exp j ^ 2) := by ring
          rw [e2, hexp, div_mul_cancel₀ _ (by positivity)]
  have hsub : {ω | ∃ u : ℝ, (T : ℝ) ≤ u ∧ ∃ a, ε ≤ Real.exp (-u) * |walkK Y n ω u a|} ⊆
      ⋃ a, ⋃ j : ℕ, E a (j + T) := by
    rintro ω ⟨u, hu, a, ha⟩
    have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg T) hu
    set j' := ⌊u⌋₊ with hj'
    have hTj : T ≤ j' := Nat.le_floor hu
    refine Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨j' - T, ?_⟩⟩
    rw [Nat.sub_add_cancel hTj]
    have hv0 : 0 ≤ NN n ^ 2 * u := by positivity
    obtain ⟨k, hk, hbound⟩ := pw_bound (fun i => Y i ω a) hv0
    refine ⟨k, ?_, ?_⟩
    · refine hk.trans (Nat.add_le_add_right ?_ 1)
      apply Nat.floor_le_of_le
      have : u ≤ (j' : ℝ) + 1 := (Nat.lt_floor_add_one u).le
      unfold NN; push_cast
      have hN' : (0:ℝ) ≤ ((n:ℝ) + 1) ^ 2 := by positivity
      calc ((n : ℝ) + 1) ^ 2 * u ≤ ((n : ℝ) + 1) ^ 2 * (j' + 1) :=
            mul_le_mul_of_nonneg_left this hN'
        _ = _ := by ring
    · have h1 : (j' : ℝ) ≤ u := Nat.floor_le hu0
      unfold walkK at ha
      rw [abs_div, abs_of_pos hN] at ha
      have h2 : ε * Real.exp u * NN n ≤ |pw (fun k => Y k ω a) (NN n ^ 2 * u)| := by
        have := mul_le_mul_of_nonneg_left ha (Real.exp_pos u).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
          mul_comm (Real.exp u) ε] at this
        rwa [le_div_iff₀ hN] at this
      calc ε * NN n * Real.exp j' ≤ ε * Real.exp u * NN n := by
            rw [mul_right_comm]; gcongr
        _ ≤ _ := h2.trans hbound
  calc P {ω | ∃ u : ℝ, (T : ℝ) ≤ u ∧ ∃ a, ε ≤ Real.exp (-u) * |walkK Y n ω u a|}
      ≤ P (⋃ a, ⋃ j : ℕ, E a (j + T)) := measure_mono hsub
    _ ≤ ∑ a, P (⋃ j : ℕ, E a (j + T)) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ a : Fin K, ∑' j : ℕ, ENNReal.ofReal ((2 / ε ^ 2) * Real.exp (-((j + T : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun a _ => (measure_iUnion_le _).trans
          (ENNReal.tsum_le_tsum fun j => hEb a (j + T))
    _ = ENNReal.ofReal (K * ((2 / ε ^ 2) * Real.exp (-(T : ℝ)) * (1 - Real.exp (-1))⁻¹)) := by
        rw [Finset.sum_congr rfl (fun a _ => tsum_ofReal_exp (2 / ε ^ 2) (by positivity) T)]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]

end

end K2b

end


/-! ## Part H -/
section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace K2b

theorem bms_exists (K : ℕ) : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
    (W : Fin K → ℝ≥0 → Ω' → ℝ), IsProbabilityMeasure P' ∧ (∀ a, IsBrownianReal (W a) P') ∧
    (∀ a t, Measurable (W a t)) ∧ (∀ a ω, Continuous fun t => W a t ω) ∧
    iIndepFun (fun a ω (t : ℝ≥0) => W a t ω) P' ∧
    (∀ a ω, Tendsto (fun t : ℝ≥0 => Real.exp (-(t : ℝ)) * W a t ω) atTop (𝓝 0)) := by
  obtain ⟨Ωb, _, Pb, B, hPb, hB, hBm, hBc, hBd⟩ := bm_exists
  refine ⟨Fin K → Ωb, inferInstance, Measure.pi (fun _ => Pb), fun a t ω => B t (ω a),
    inferInstance, fun a => ?_, fun a t => (hBm t).comp (measurable_pi_apply a),
    fun a ω => hBc (ω a), ?_, fun a ω => hBd (ω a)⟩
  · exact { toIsPreBrownianReal := ⟨fun I => (hB.hasLaw I).comp
              (measurePreserving_eval (fun _ => Pb) a).hasLaw⟩
            cont := Eventually.of_forall fun ω => hBc (ω a) }
  · exact iIndepFun_pi (X := fun _ (ωb : Ωb) (t : ℝ≥0) => B t ωb)
      (fun _ => (measurable_pi_lambda _ fun t => hBm t).aemeasurable)

/-- compression `[0,1) → [0,∞)`. -/
noncomputable def cinv (s : ℝ) : ℝ := s / (1 - s)

/-- compressed and damped path on `[0,1]`. -/
noncomputable def Zc {K : ℕ} (X : ℝ → Fin K → ℝ) (s : ℝ) : Fin K → ℝ :=
  if s < 1 then Real.exp (-(cinv s)) • X (cinv s) else 0

/-- the time change `[0,∞) → [0,1)`. -/
noncomputable def cc (t : ℝ) : ℝ := max t 0 / (1 + max t 0)

lemma continuous_cc : Continuous cc := by
  unfold cc
  refine Continuous.div (by fun_prop) (by fun_prop) (fun t => ?_)
  have := le_max_right t 0; linarith

lemma cc_of_nonneg {t : ℝ} (ht : 0 ≤ t) : cc t = t / (1 + t) := by
  unfold cc; rw [max_eq_left ht]

lemma cc_mem {t : ℝ} (ht : 0 ≤ t) : cc t ∈ Set.Ico (0 : ℝ) 1 := by
  rw [cc_of_nonneg ht]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

lemma cc_strictMonoOn : StrictMonoOn cc (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rw [cc_of_nonneg ha, cc_of_nonneg hb, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma cinv_cc {t : ℝ} (ht : 0 ≤ t) : cinv (cc t) = t := by
  rw [cc_of_nonneg ht]; unfold cinv
  have : (1 : ℝ) + t ≠ 0 := by linarith
  field_simp
  ring

lemma Zc_cc {K : ℕ} (X : ℝ → Fin K → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t • Zc X (cc t) = X t := by
  unfold Zc
  rw [if_pos (cc_mem ht).2, cinv_cc ht, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul]

lemma cinv_nonneg {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : 0 ≤ cinv s := by
  unfold cinv; exact div_nonneg h0 (by linarith)

lemma cinv_le {s T : ℝ} (h1 : s < 1) (hs : s ≤ (T + 1) / (T + 2)) (hT : 0 ≤ T) :
    cinv s ≤ T + 1 := by
  unfold cinv
  rw [div_le_iff₀ (by linarith)]
  rw [le_div_iff₀ (by linarith)] at hs
  nlinarith

lemma le_cinv {s T : ℝ} (h1 : s < 1) (hs : T / (T + 1) ≤ s) (hT : 0 ≤ T) :
    T ≤ cinv s := by
  unfold cinv
  rw [le_div_iff₀ (by linarith)]
  rw [div_le_iff₀ (by linarith)] at hs
  nlinarith

lemma abs_exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]; exact this hv hu (le_of_not_ge huv)
  have h1 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by linarith [Real.add_one_le_exp (-(v - u))]
  have h3 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [h3]
  nlinarith [Real.exp_pos (-u)]

lemma isCadlag01_of_continuousOn {K : ℕ} {x : ℝ → Fin K → ℝ}
    (h : ContinuousOn x (Set.Icc 0 1)) : Reiman84.QueueLength.IsCadlag01 x := by
  refine ⟨fun t ht => (h t ⟨ht.1, ht.2.le⟩).mono (Set.Icc_subset_Icc ht.1 le_rfl), fun t ht => ?_⟩
  exact ⟨x t, ((h t ⟨ht.1.le, ht.2⟩).mono (fun r hr => ⟨hr.1, hr.2.le.trans ht.2⟩))⟩

lemma continuousOn_Zc {K : ℕ} (X : ℝ → Fin K → ℝ) (hX : Continuous X)
    (hdec : ∀ ε > 0, ∃ T : ℝ, ∀ u ≥ T, ∀ a, Real.exp (-u) * |X u a| < ε) :
    ContinuousOn (Zc X) (Set.Icc 0 1) := by
  intro s hs
  rcases lt_or_eq_of_le hs.2 with h1 | h1
  · apply ContinuousAt.continuousWithinAt
    have heq : Zc X =ᶠ[𝓝 s] fun r => Real.exp (-(cinv r)) • X (cinv r) := by
      filter_upwards [Iio_mem_nhds h1] with r hr
      unfold Zc; rw [if_pos (show r < 1 from hr)]
    refine ContinuousAt.congr ?_ heq.symm
    have hc : ContinuousAt cinv s := by
      unfold cinv
      exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by linarith)
    exact ((Real.continuous_exp.continuousAt.comp hc.neg).smul (hX.continuousAt.comp hc))
  · subst h1
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨T, hT⟩ := hdec ε hε
    set T' := max T 0
    refine ⟨1 / (T' + 1), by positivity, fun {r} hr hd => ?_⟩
    have hZ1 : Zc X 1 = 0 := by unfold Zc; simp
    rw [hZ1, dist_zero_right]
    by_cases hr1 : r < 1
    · unfold Zc; rw [if_pos hr1]
      rw [pi_norm_lt_iff hε]
      intro a
      have hu : T ≤ cinv r := by
        refine le_trans (le_max_left T 0) (le_cinv hr1 ?_ (le_max_right T 0))
        rw [Real.dist_eq, abs_of_neg (by linarith)] at hd
        have : 1 - r < 1 / (T' + 1) := by linarith
        rw [div_le_iff₀ (by positivity)]
        rw [lt_div_iff₀ (by positivity)] at this
        nlinarith
      have := hT _ hu a
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact this
    · have : r = 1 := le_antisymm hr.2 (not_lt.1 hr1)
      subst this; rw [hZ1, norm_zero]; exact hε

lemma Zc_small {K : ℕ} (X : ℝ → Fin K → ℝ) {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (h1 : ∀ u ≥ T, ∀ a, Real.exp (-u) * |X u a| < ε) {r : ℝ} (hr : T / (T + 1) ≤ r) (a : Fin K) :
    |Zc X r a| < ε := by
  unfold Zc
  by_cases hr1 : r < 1
  · rw [if_pos hr1, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact h1 _ (le_cinv hr1 hr hT) a
  · rw [if_neg hr1]; simpa using hε

lemma Zc_modulus {K : ℕ} (X : ℝ → Fin K → ℝ) (ε T A δ' : ℝ) (hε : 0 < ε) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hδ' : 0 < δ')
    (h1 : ∀ u ≥ T, ∀ a, Real.exp (-u) * |X u a| < ε / 4)
    (h2 : ∀ u ∈ Set.Icc 0 (T + 1), ∀ a, |X u a| < A)
    (h3 : ∀ u ∈ Set.Icc 0 (T + 1), ∀ v ∈ Set.Icc 0 (T + 1), |u - v| ≤ δ' →
      ∀ a, |X u a - X v a| < ε / 4) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |s - t| ≤ min (δ' / (T + 2) ^ 2) (min (ε / (4 * (A + 1) * (T + 2) ^ 2))
        (1 / ((T + 1) * (T + 2)))) → ‖Zc X s - Zc X t‖ < ε := by
  intro s hs t ht hst
  rw [pi_norm_lt_iff hε]
  intro a
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hd1 : |s - t| ≤ δ' / (T + 2) ^ 2 := hst.trans (min_le_left _ _)
  have hd2 : |s - t| ≤ ε / (4 * (A + 1) * (T + 2) ^ 2) :=
    hst.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : |s - t| ≤ 1 / ((T + 1) * (T + 2)) :=
    hst.trans ((min_le_right _ _).trans (min_le_right _ _))
  set c1 := (T + 1) / (T + 2)
  have hgap : c1 - 1 / ((T + 1) * (T + 2)) = T / (T + 1) := by
    simp only [c1]; field_simp; ring
  by_cases hc : s ≤ c1 ∧ t ≤ c1
  · have hc1 : c1 < 1 := by simp only [c1]; rw [div_lt_one (by linarith)]; linarith
    have hs1 : s < 1 := lt_of_le_of_lt hc.1 hc1
    have ht1 : t < 1 := lt_of_le_of_lt hc.2 hc1
    set u := cinv s
    set v := cinv t
    have hu : u ∈ Set.Icc 0 (T + 1) := ⟨cinv_nonneg hs.1 hs1, cinv_le hs1 hc.1 hT⟩
    have hv : v ∈ Set.Icc 0 (T + 1) := ⟨cinv_nonneg ht.1 ht1, cinv_le ht1 hc.2 hT⟩
    have huv : |u - v| ≤ |s - t| * (T + 2) ^ 2 := by
      have e : u - v = (s - t) / ((1 - s) * (1 - t)) := by
        simp only [u, v, cinv]
        have : (1 : ℝ) - s ≠ 0 := by linarith
        have : (1 : ℝ) - t ≠ 0 := by linarith
        field_simp; ring
      have hs2 : 1 / (T + 2) ≤ 1 - s := by
        have : s ≤ (T + 1) / (T + 2) := hc.1
        have e2 : 1 - (T + 1) / (T + 2) = 1 / (T + 2) := by field_simp; ring
        linarith
      have ht2 : 1 / (T + 2) ≤ 1 - t := by
        have : t ≤ (T + 1) / (T + 2) := hc.2
        have e2 : 1 - (T + 1) / (T + 2) = 1 / (T + 2) := by field_simp; ring
        linarith
      have hp : 1 / (T + 2) ^ 2 ≤ (1 - s) * (1 - t) := by
        rw [show (1 : ℝ) / (T + 2) ^ 2 = (1 / (T + 2)) * (1 / (T + 2)) by
          rw [div_mul_div_comm, one_mul, sq]]
        exact mul_le_mul hs2 ht2 (by positivity) (by linarith)
      rw [e, abs_div, abs_of_pos (by nlinarith : (0:ℝ) < (1 - s) * (1 - t))]
      rw [div_le_iff₀ (by nlinarith : (0:ℝ) < (1 - s) * (1 - t))]
      have h0 : 0 ≤ |s - t| := abs_nonneg _
      have : |s - t| = |s - t| * (T + 2) ^ 2 * (1 / (T + 2) ^ 2) := by
        rw [mul_assoc, mul_one_div_cancel (by positivity), mul_one]
      calc |s - t| = |s - t| * (T + 2) ^ 2 * (1 / (T + 2) ^ 2) := this
        _ ≤ |s - t| * (T + 2) ^ 2 * ((1 - s) * (1 - t)) := by gcongr
    have hT2 : (0 : ℝ) < (T + 2) ^ 2 := by positivity
    have huv1 : |u - v| ≤ δ' := by
      have := mul_le_mul_of_nonneg_right hd1 hT2.le
      rw [div_mul_cancel₀ _ hT2.ne'] at this; linarith
    have huv2 : |u - v| ≤ ε / (4 * (A + 1)) := by
      have := mul_le_mul_of_nonneg_right hd2 hT2.le
      rw [show ε / (4 * (A + 1) * (T + 2) ^ 2) * (T + 2) ^ 2 = ε / (4 * (A + 1)) by
        field_simp] at this
      linarith
    unfold Zc
    rw [if_pos hs1, if_pos ht1]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hXu := h2 u hu a
    have hXuv := h3 u hu v hv huv1 a
    have hev : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hv.1])
    have hexp := abs_exp_neg_sub_le hu.1 hv.1
    have hXu' := hXu.le
    have hXuv' := hXuv.le
    calc |Real.exp (-u) * X u a - Real.exp (-v) * X v a|
        = |(Real.exp (-u) - Real.exp (-v)) * X u a + Real.exp (-v) * (X u a - X v a)| := by
          congr 1; ring
      _ ≤ |Real.exp (-u) - Real.exp (-v)| * |X u a| + Real.exp (-v) * |X u a - X v a| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-v))]
      _ ≤ |u - v| * A + 1 * (ε / 4) := by
          gcongr
      _ ≤ ε / (4 * (A + 1)) * A + ε / 4 := by rw [one_mul]; gcongr
      _ < ε := by
          have : ε / (4 * (A + 1)) * A ≤ ε / 4 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          linarith
  · -- both are close to 1
    have hboth : T / (T + 1) ≤ s ∧ T / (T + 1) ≤ t := by
      rw [not_and_or] at hc
      have habs := abs_le.1 hd3
      rcases hc with h | h
      · push_neg at h; constructor <;> linarith
      · push_neg at h; constructor <;> linarith
    have h1' := Zc_small X (by linarith : 0 < ε / 4) hT h1 hboth.1 a
    have h2' := Zc_small X (by linarith : 0 < ε / 4) hT h1 hboth.2 a
    calc |Zc X s a - Zc X t a| ≤ |Zc X s a| + |Zc X t a| := abs_sub _ _
      _ < ε := by linarith

end K2b

end


/-! ## Part I -/
section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace K2b

lemma measurable_Zc_apply {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ℝ → Fin K → ℝ)
    (hF : ∀ u a, Measurable (fun ω => F ω u a)) (s : ℝ) (a : Fin K) :
    Measurable (fun ω => Zc (F ω) s a) := by
  unfold Zc
  split_ifs
  · exact measurable_const.mul (hF _ a)
  · exact measurable_const

lemma measurable_onUnit_Zc {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ℝ → Fin K → ℝ)
    (hF : ∀ u a, Measurable (fun ω => F ω u a)) :
    Measurable (fun ω => Reiman84.QueueLength.onUnit (Zc (F ω))) :=
  measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun a =>
    measurable_Zc_apply F hF _ a

section
variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → Fin K → ℝ}

lemma tendsto_tail_const (K : ℕ) (ε : ℝ) :
    Tendsto (fun T : ℕ => ENNReal.ofReal (K * ((2 / ε ^ 2) * Real.exp (-(T : ℝ)) *
      (1 - Real.exp (-1))⁻¹))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  apply ENNReal.tendsto_ofReal
  have : Tendsto (fun T : ℕ => Real.exp (-(T : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have := ((this.const_mul (2 / ε ^ 2)).mul_const ((1 - Real.exp (-1))⁻¹)).const_mul (K : ℝ)
  simpa using this

lemma IsStd.ae_decay (hY : IsStd P Y) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ T : ℝ, ∀ u ≥ T, ∀ a, Real.exp (-u) * |walkK Y n ω u a| < ε := by
  set bad : ℕ → Set Ω := fun k => ⋂ T : ℕ,
    {ω | ∃ u : ℝ, (T : ℝ) ≤ u ∧ ∃ a, 1 / ((k : ℝ) + 1) ≤ Real.exp (-u) * |walkK Y n ω u a|}
  have hbad : ∀ k, P (bad k) = 0 := by
    intro k
    refine le_antisymm (ge_of_tendsto' (tendsto_tail_const K (1 / ((k : ℝ) + 1))) fun T => ?_)
      bot_le
    exact (measure_mono (Set.iInter_subset _ T)).trans (hY.tail_bound _ (by positivity) T n)
  have : ∀ᵐ ω ∂P, ∀ k, ω ∉ bad k := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (hbad k)
  filter_upwards [this] with ω hω
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have h := hω k
  simp only [bad, Set.mem_iInter, not_forall] at h
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun u hu a => ?_⟩
  simp only [Set.mem_setOf_eq, not_exists, not_and, not_le] at hT
  exact (hT u hu a).trans hk

lemma lipschitz_smul_comp {m K : ℕ} (w : Fin m → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    LipschitzWith 1 (fun y : Fin m → Fin K → ℝ => fun i => w i • y i) := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simp only [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc |w i| * ‖y i - y' i‖ ≤ 1 * ‖y i - y' i‖ := by gcongr; exact hw i
    _ = ‖(y - y') i‖ := by rw [one_mul]; rfl
    _ ≤ ‖y - y'‖ := norm_le_pi_norm _ i

theorem IsStd.coupling {K : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → Fin K → ℝ} (hY : IsStd P Y) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W : Fin K → ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ a, IsBrownianReal (W a) P') ∧
      (∀ a t, Measurable (W a t)) ∧ (∀ a ω, Continuous fun t => W a t ω) ∧
      iIndepFun (fun a ω (t : ℝ≥0) => W a t ω) P' ∧
      BellWilliams2001.ThresholdPolicy.CouplingConverges P P' (fun n ω t => walkK Y n ω t)
        (fun ω t a => W a t.toNNReal ω) := by
  obtain ⟨Ω', _, P', W, hP', hW, hWm, hWc, hWind, hWd⟩ := bms_exists K
  refine ⟨Ω', inferInstance, P', W, hP', hW, hWm, hWc, hWind, ?_⟩
  set x : Ω' → ℝ → Fin K → ℝ := fun ω t a => W a t.toNNReal ω with hx
  set Xw : ℕ → Ω → ℝ → Fin K → ℝ := fun n ω t => walkK Y n ω t with hXw
  have hxc : ∀ ω, Continuous (x ω) := fun ω =>
    continuous_pi fun a => (hWc a ω).comp continuous_real_toNNReal
  have hxd : ∀ ω, ∀ ε > 0, ∃ T : ℝ, ∀ u ≥ T, ∀ a, Real.exp (-u) * |x ω u a| < ε := by
    intro ω ε hε
    have hev : ∀ᶠ t : ℝ≥0 in atTop, ∀ a, |Real.exp (-(t : ℝ)) * W a t ω| < ε := by
      rw [Filter.eventually_all]
      intro a
      have := (hWd a ω).eventually (Metric.ball_mem_nhds 0 hε)
      filter_upwards [this] with t ht
      simpa [Real.dist_eq] using ht
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun u hu a => ?_⟩
    have hu0 : 0 ≤ u := le_trans N.2 hu
    have hN' : N ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; exact hu
    have := hN _ hN' a
    rw [Real.coe_toNNReal _ hu0, abs_mul, abs_of_pos (Real.exp_pos _)] at this
    exact this
  have hxm : ∀ u a, Measurable (fun ω => x ω u a) := fun u a => hWm a _
  have hXm : ∀ n u a, Measurable (fun ω => Xw n ω u a) := fun n u a =>
    (measurable_pi_apply a).comp (measurable_walkK hY n u)
  -- Reiman's criterion
  have hweak : Reiman84.QueueLength.WeakConvD (fun _ => P) (fun n ω => Zc (Xw n ω)) P'
      (fun ω => Zc (x ω)) := by
    refine Reiman84.QueueLength.weakConvD_of_fdd_and_modulus (fun _ => P)
      (fun n ω => Zc (Xw n ω)) P' (fun ω => Zc (x ω)) (fun _ => inferInstance) hP'
      (fun n => ⟨(measurable_onUnit_Zc _ (hXm n)).aemeasurable, ?_⟩)
      (fun t => measurable_pi_lambda _ fun a => measurable_Zc_apply _ hxm t a)
      (fun ω => continuousOn_Zc _ (hxc ω) (hxd ω)) ?_ ?_
    · filter_upwards [hY.ae_decay n] with ω hω
      exact isCadlag01_of_continuousOn
        (continuousOn_Zc _ (continuous_walkK Y n ω) hω)
    · -- f.d.d.
      intro m τ hτ f ⟨C, hC⟩ ⟨L, hL⟩
      set u : Fin m → ℝ := fun i => if τ i < 1 then cinv (τ i) else 0 with hu
      set w : Fin m → ℝ := fun i => if τ i < 1 then Real.exp (-(cinv (τ i))) else 0 with hw
      have hu0 : ∀ i, 0 ≤ u i := by
        intro i; simp only [hu]; split_ifs with h
        · exact cinv_nonneg (hτ i).1 h
        · exact le_rfl
      have hw1 : ∀ i, |w i| ≤ 1 := by
        intro i; simp only [hw]; split_ifs with h
        · rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.2 (by linarith [cinv_nonneg (hτ i).1 h])
        · simp
      have hZ : ∀ (F : ℝ → Fin K → ℝ) i, Zc F (τ i) = w i • F (u i) := by
        intro F i; simp only [Zc, hu, hw]; split_ifs with h <;> simp
      simp_rw [hZ]
      have hL' := hL.comp (lipschitz_smul_comp (K := K) w hw1)
      have := hY.fdd_walk W hW hWm hWind u hu0
        (fun y => f (fun i => w i • y i)) C (fun y => hC _) _ hL'
      simpa [hXw, hx] using this
    · -- modulus
      intro ε hε η hη
      have hε4 : 0 < ε / 4 := by positivity
      obtain ⟨T, hT⟩ := ((tendsto_tail_const K (ε / 4)).eventually
        (ge_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hη)))).exists
      obtain ⟨A, hA, δ', hδ', hev⟩ := hY.modulus_T (T + 1) (by omega) (ε / 4) (η / 2) hε4
        (half_pos hη)
      set δ := min (δ' / ((T : ℝ) + 2) ^ 2) (min (ε / (4 * (A + 1) * ((T : ℝ) + 2) ^ 2))
        (1 / (((T : ℝ) + 1) * ((T : ℝ) + 2)))) with hδ
      refine ⟨δ, by positivity, ?_⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      refine ⟨N, fun n hn => ?_⟩
      have hmod := hN n hn
      have htail := hY.tail_bound (ε / 4) hε4 T n
      have hcast : (((T + 1 : ℕ) : ℝ)) = (T : ℝ) + 1 := by push_cast; ring
      refine (measure_mono (t := {ω | ∃ u : ℝ, (T : ℝ) ≤ u ∧ ∃ a,
          ε / 4 ≤ Real.exp (-u) * |walkK Y n ω u a|} ∪ {ω | ∃ a,
          (∃ u ∈ Set.Icc (0:ℝ) ((T + 1 : ℕ) : ℝ), A ≤ |walkK Y n ω u a|) ∨
          ∃ u ∈ Set.Icc (0:ℝ) ((T + 1 : ℕ) : ℝ), ∃ v ∈ Set.Icc (0:ℝ) ((T + 1 : ℕ) : ℝ),
            |u - v| ≤ δ' ∧ ε / 4 ≤ |walkK Y n ω u a - walkK Y n ω v a|}) ?_).trans
        ((measure_union_le _ _).trans ?_)
      · intro ω hω
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_and, not_le] at hc
        obtain ⟨hc1, hc2⟩ := hc
        obtain ⟨s, hs, t, ht, hst, hε'⟩ := hω
        have := Zc_modulus (Xw n ω) ε T A δ' hε (Nat.cast_nonneg T) hA.le hδ'
          (fun u hu a => hc1 u hu a)
          (fun u hu a => ((hc2 a).1 u (by rw [hcast]; exact hu)))
          (fun u hu v hv huv a => (hc2 a).2 u (by rw [hcast]; exact hu) v
            (by rw [hcast]; exact hv) huv)
          s hs t ht hst
        exact absurd hε' (not_le.2 this)
      · calc _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add (htail.trans hT) hmod
          _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  exact ManyServerQED.Scheduling.unit_interval_coupling_lift P P' Xw x
    (fun n ω => Zc (Xw n ω)) (fun ω => Zc (x ω)) cc Real.exp continuous_cc Real.continuous_exp
    cc_strictMonoOn (fun t ht => cc_mem ht) (fun n ω t ht => Zc_cc _ ht) (fun ω t ht => Zc_cc _ ht)
    (fun n => (measurable_onUnit_Zc _ (hXm n)).aemeasurable)
    (measurable_onUnit_Zc _ hxm).aemeasurable
    (fun ω => continuousOn_Zc _ (hxc ω) (hxd ω)) hweak

end

end K2b

end


/-! ## Part J -/
section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace K2b

/-- dyadic approximation from above. -/
noncomputable def qd (L : ℕ) (t : ℝ≥0) : ℝ≥0 := dy L ⌈(2 : ℝ≥0) ^ L * t⌉₊

lemma qd_ge (L : ℕ) (t : ℝ≥0) : (t : ℝ) ≤ qd L t := by
  simp only [qd, dy_coe]
  rw [le_div_iff₀ (by positivity)]
  have h3 := NNReal.coe_le_coe.2 (Nat.le_ceil ((2 : ℝ≥0) ^ L * t))
  push_cast at h3; linarith

lemma qd_le (L : ℕ) (t : ℝ≥0) : (qd L t : ℝ) ≤ t + (1 / 2) ^ L := by
  simp only [qd, dy_coe]
  rw [div_le_iff₀ (by positivity)]
  have h2 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ≥0) ≤ (2 : ℝ≥0) ^ L * t)
  have h3 : ((⌈(2 : ℝ≥0) ^ L * t⌉₊ : ℝ≥0) : ℝ) < ((2 : ℝ≥0) ^ L * t + 1 : ℝ≥0) :=
    NNReal.coe_lt_coe.2 h2
  push_cast at h3
  have : ((t : ℝ) + (1 / 2) ^ L) * 2 ^ L = 2 ^ L * t + 1 := by
    rw [add_mul, one_div_pow, one_div, inv_mul_cancel₀ (by positivity)]; ring
  rw [this]; exact h3.le

lemma dy_lift (L d i : ℕ) : dy L i = dy (L + d) (i * 2 ^ d) := by
  apply NNReal.eq; rw [dy_coe, dy_coe]; push_cast; rw [pow_add]; field_simp

lemma qd_dist (L L' : ℕ) (t s : ℝ≥0) (hL : L ≤ L') :
    ∃ i j, qd L t = dy L' i ∧ qd L' s = dy L' j := by
  refine ⟨⌈(2 : ℝ≥0) ^ L * t⌉₊ * 2 ^ (L' - L), ⌈(2 : ℝ≥0) ^ L' * s⌉₊, ?_, rfl⟩
  simp only [qd]
  rw [dy_lift L (L' - L), Nat.add_sub_cancel' hL]

lemma tendsto_qd (t : ℝ≥0) : Tendsto (fun L => qd L t) atTop (𝓝[≥] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun L => ?_⟩
  · rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (qd_ge · t)
      (qd_le · t)
    have : Tendsto (fun L : ℕ => (t : ℝ) + (1 / 2 : ℝ) ^ L) atTop (𝓝 ((t : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simpa using this
  · exact_mod_cast qd_ge L t

/-- uniform continuity on dyadics (measurable condition). -/
def UCD {K : ℕ} (g : ℝ≥0 → Fin K → ℝ) : Prop :=
  ∀ T k : ℕ, ∃ L0 : ℕ, ∀ L i j : ℕ, (dy L i : ℝ) ≤ T → (dy L j : ℝ) ≤ T →
    dist (dy L i) (dy L j) ≤ (1 / 2 : ℝ) ^ L0 → dist (g (dy L i)) (g (dy L j)) ≤ 1 / ((k : ℝ) + 1)

lemma measurableSet_UCD {K : ℕ} : MeasurableSet {g : ℝ≥0 → Fin K → ℝ | UCD g} := by
  simp only [UCD, Set.setOf_forall, Set.setOf_exists]
  refine MeasurableSet.iInter fun T => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun L0 =>
    MeasurableSet.iInter fun L => MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (by fun_prop) measurable_const

lemma UCD_of_continuous {K : ℕ} {g : ℝ≥0 → Fin K → ℝ} (hg : Continuous g) : UCD g := by
  intro T k
  have hu := (isCompact_Icc (a := (0 : ℝ≥0)) (b := (T : ℝ≥0))).uniformContinuousOn_of_continuous
    hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hδ'⟩ := hu (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨L0, hL0⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨L0, fun L i j hi hj hd => (hδ' _ ⟨bot_le, ?_⟩ _ ⟨bot_le, ?_⟩
    (lt_of_le_of_lt hd hL0)).le⟩
  · exact_mod_cast hi
  · exact_mod_cast hj

/-- continuous extension from dyadics. -/
noncomputable def ext {K : ℕ} (g : ℝ≥0 → Fin K → ℝ) (t : ℝ≥0) : Fin K → ℝ :=
  limUnder atTop (fun L => g (qd L t))

lemma dist_qd_le (L L' : ℕ) (t s : ℝ≥0) (hL : L ≤ L') :
    dist (qd L t) (qd L' s) ≤ dist t s + (1 / 2 : ℝ) ^ L := by
  rw [NNReal.dist_eq, NNReal.dist_eq]
  have h1 := qd_ge L t; have h2 := qd_le L t; have h3 := qd_ge L' s; have h4 := qd_le L' s
  have h5 : (1 / 2 : ℝ) ^ L' ≤ (1 / 2) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
  rw [abs_le]; constructor <;> cases abs_le.1 (le_refl |(t : ℝ) - s|) <;>
    nlinarith [abs_nonneg ((t : ℝ) - s), le_abs_self ((t : ℝ) - s), neg_abs_le ((t : ℝ) - s)]

lemma UCD_close {K : ℕ} {g : ℝ≥0 → Fin K → ℝ} (hg : UCD g) (T k : ℕ) :
    ∃ L0 : ℕ, ∀ L L' : ℕ, L0 + 1 ≤ L → L ≤ L' → ∀ t s : ℝ≥0, (t : ℝ) + 1 ≤ T → (s : ℝ) + 1 ≤ T →
      dist t s ≤ (1 / 2 : ℝ) ^ (L0 + 1) →
      dist (g (qd L t)) (g (qd L' s)) ≤ 1 / ((k : ℝ) + 1) := by
  obtain ⟨L0, hL0⟩ := hg T k
  refine ⟨L0, fun L L' hL hLL' t s ht hs hts => ?_⟩
  obtain ⟨i, j, hi, hj⟩ := qd_dist L L' t s hLL'
  rw [hi, hj]
  have hpow : (1 / 2 : ℝ) ^ L ≤ (1 / 2) ^ (L0 + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
  refine hL0 L' i j ?_ ?_ ?_
  · rw [← hi]; have := qd_le L t
    have : (1 / 2 : ℝ) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · rw [← hj]; have := qd_le L' s
    have : (1 / 2 : ℝ) ^ L' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · rw [← hi, ← hj]
    refine (dist_qd_le L L' t s hLL').trans ?_
    have : (1 / 2 : ℝ) ^ L0 = (1 / 2) ^ (L0 + 1) + (1 / 2) ^ (L0 + 1) := by rw [pow_succ]; ring
    linarith

lemma ext_tendsto {K : ℕ} {g : ℝ≥0 → Fin K → ℝ} (hg : UCD g) (t : ℝ≥0) :
    Tendsto (fun L => g (qd L t)) atTop (𝓝 (ext g t)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨L0, hL0⟩ := UCD_close hg (⌈(t : ℝ)⌉₊ + 1) k
  have hT : (t : ℝ) + 1 ≤ ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (t : ℝ)]
  refine ⟨L0 + 1, fun n hn => ?_⟩
  rw [dist_comm]
  exact lt_of_le_of_lt (hL0 (L0 + 1) n le_rfl hn t t hT hT (by simp)) hk

lemma ext_continuous {K : ℕ} {g : ℝ≥0 → Fin K → ℝ} (hg : UCD g) : Continuous (ext g) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨L0, hL0⟩ := UCD_close hg (⌈(t : ℝ)⌉₊ + 2) k
  refine ⟨min ((1 / 2 : ℝ) ^ (L0 + 1)) 1, by positivity, fun s hs => ?_⟩
  have hs1 : dist s t < 1 := lt_of_lt_of_le hs (min_le_right _ _)
  have hs2 : dist s t ≤ (1 / 2 : ℝ) ^ (L0 + 1) := (lt_of_lt_of_le hs (min_le_left _ _)).le
  have hT : (t : ℝ) + 1 ≤ ((⌈(t : ℝ)⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (t : ℝ)]
  have hTs : (s : ℝ) + 1 ≤ ((⌈(t : ℝ)⌉₊ + 2 : ℕ) : ℝ) := by
    rw [NNReal.dist_eq] at hs1
    push_cast; linarith [Nat.le_ceil (t : ℝ), (abs_lt.1 hs1).2]
  have hlim := (ext_tendsto hg s).prodMk_nhds (ext_tendsto hg t)
  have := le_of_tendsto (continuous_dist.tendsto _ |>.comp hlim)
    (eventually_atTop.2 ⟨L0 + 1, fun L hL => hL0 L L hL le_rfl s t hTs hT hs2⟩)
  exact lt_of_le_of_lt this hk

lemma ext_eq {K : ℕ} {g : ℝ≥0 → Fin K → ℝ} (hg : UCD g) (t : ℝ≥0)
    (hr : ContinuousWithinAt g (Set.Ici t) t) : ext g t = g t :=
  tendsto_nhds_unique (ext_tendsto hg t) (hr.tendsto.comp (tendsto_qd t))

lemma law_transfer {K : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Q₁ : Measure Ω₁} {Q₂ : Measure Ω₂} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (U : Ω₁ → (ℝ≥0 → Fin K → ℝ)) (V : Ω₂ → (ℝ≥0 → Fin K → ℝ)) (hU : Measurable U)
    (hV : Measurable V) (hmap : Q₁.map U = Q₂.map V)
    (hB : ∀ a, IsPreBrownianReal (fun t ω => V ω t a) Q₂)
    (hind : iIndepFun (fun a ω (t : ℝ≥0) => V ω t a) Q₂) :
    (∀ a, IsPreBrownianReal (fun t ω => U ω t a) Q₁) ∧
      iIndepFun (fun a ω (t : ℝ≥0) => U ω t a) Q₁ := by
  have key : ∀ {γ : Type} [MeasurableSpace γ] (g : (ℝ≥0 → Fin K → ℝ) → γ), Measurable g →
      Q₁.map (g ∘ U) = Q₂.map (g ∘ V) := by
    intro γ _ g hg
    rw [← Measure.map_map hg hU, ← Measure.map_map hg hV, hmap]
  constructor
  · intro a
    refine ⟨fun I => ?_⟩
    have h2 := (hB a).hasLaw I
    have hg : Measurable (fun p : ℝ≥0 → Fin K → ℝ => I.restrict (fun t => p t a)) :=
      measurable_pi_lambda _ fun t => (measurable_pi_apply a).comp (measurable_pi_apply _)
    refine ⟨(hg.comp hU).aemeasurable, ?_⟩
    have := key _ hg
    simp only [Function.comp_def] at this
    rw [this]; exact h2.map_eq
  · have hgU : ∀ a, Measurable (fun ω (t : ℝ≥0) => U ω t a) := fun a =>
      measurable_pi_lambda _ fun t => (measurable_pi_apply a).comp ((measurable_pi_apply t).comp hU)
    have hgV : ∀ a, Measurable (fun ω (t : ℝ≥0) => V ω t a) := fun a =>
      measurable_pi_lambda _ fun t => (measurable_pi_apply a).comp ((measurable_pi_apply t).comp hV)
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun a => (hgU a).aemeasurable)]
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun a => (hgV a).aemeasurable)] at hind
    have e1 := key (fun p (a : Fin K) (t : ℝ≥0) => p t a)
      (measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun t =>
        (measurable_pi_apply a).comp (measurable_pi_apply t))
    simp only [Function.comp_def] at e1
    rw [e1, hind]
    congr 1; funext a
    have e2 := key (fun p (t : ℝ≥0) => p t a)
      (measurable_pi_lambda _ fun t => (measurable_pi_apply a).comp (measurable_pi_apply t))
    simp only [Function.comp_def] at e2
    exact e2.symm

lemma supDist_lt {K : ℕ} {f g : ℝ → Fin K → ℝ} {T ε : ℝ}
    (h : BellWilliams2001.ThresholdPolicy.supDist f g T < ENNReal.ofReal ε) :
    ∀ s ∈ Set.Icc 0 T, ∀ i, |f s i - g s i| < ε := by
  intro s hs i
  have h1 : ENNReal.ofReal (∑ j, |f s j - g s j|) < ENNReal.ofReal ε := by
    refine lt_of_le_of_lt ?_ h
    unfold BellWilliams2001.ThresholdPolicy.supDist
    exact le_iSup₂ (f := fun s (_ : s ∈ Set.Icc 0 T) => ENNReal.ofReal (∑ j, |f s j - g s j|)) s hs
  rw [ENNReal.ofReal_lt_ofReal_iff'] at h1
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => |f s j - g s j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)) h1.1

lemma eventually_unif {K : ℕ} {f : ℕ → ℝ → Fin K → ℝ} {g : ℝ → Fin K → ℝ} {T : ℝ}
    (h : Tendsto (fun n => BellWilliams2001.ThresholdPolicy.supDist (f n) g T) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ s ∈ Set.Icc 0 T, ∀ i, |f n s i - g s i| < ε := by
  filter_upwards [h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with n hn
  exact supDist_lt hn

/-- right continuity is preserved by uniform limits. -/
lemma rightCont_of_unif {K : ℕ} {f : ℕ → ℝ → Fin K → ℝ} {g : ℝ → Fin K → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ n i, ContinuousWithinAt (fun s => f n s i) (Set.Ici t) t)
    (h : Tendsto (fun n => BellWilliams2001.ThresholdPolicy.supDist (f n) g (t + 1)) atTop (𝓝 0)) :
    ContinuousWithinAt g (Set.Ici t) t := by
  rw [continuousWithinAt_pi]
  intro i
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := (eventually_unif h (by positivity : 0 < ε / 3)).exists
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hf n i) (ε / 3) (by positivity)
  refine ⟨min δ 1, by positivity, fun {s} hs hd => ?_⟩
  have hs1 : s ∈ Set.Icc 0 (t + 1) := by
    refine ⟨le_trans ht hs, ?_⟩
    have := lt_of_lt_of_le hd (min_le_right _ _)
    rw [Real.dist_eq] at this; linarith [(abs_lt.1 this).2]
  have h1 := hn s hs1 i
  have h2 := hn t ⟨ht, by linarith⟩ i
  have h3 := hδ' hs (lt_of_lt_of_le hd (min_le_left _ _))
  rw [Real.dist_eq] at h3 ⊢
  calc |g s i - g t i| ≤ |f n s i - g s i| + |f n s i - f n t i| + |f n t i - g t i| := by
        have := abs_sub_le (g s i) (f n s i) (g t i)
        have h4 := abs_sub_le (f n s i) (f n t i) (g t i)
        rw [abs_sub_comm (g s i) (f n s i)] at this; linarith
    _ < ε := by linarith

end K2b

end


/-! ## Part K -/
section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace K2b

/-- grid times. -/
noncomputable def tq (n k : ℕ) : ℝ≥0 := ((k : ℝ) / NN n ^ 2).toNNReal

lemma tq_coe (n k : ℕ) : (tq n k : ℝ) = (k : ℝ) / NN n ^ 2 := by
  unfold tq; rw [Real.coe_toNNReal _ (by have := NN_pos n; positivity)]

/-- recovery of steps from a path. -/
noncomputable def Rn {K : ℕ} (n : ℕ) (g : ℝ≥0 → Fin K → ℝ) (k : ℕ) (a : Fin K) : ℝ :=
  NN n * (g (tq n (k + 1)) a - g (tq n k) a)

lemma measurable_Rn {K : ℕ} (n : ℕ) : Measurable (Rn (K := K) n) :=
  measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun a => by
    unfold Rn; fun_prop

lemma Rn_walk {K : ℕ} {Ω : Type*} (Y : ℕ → Ω → Fin K → ℝ) (n : ℕ) (ω : Ω) :
    Rn n (fun t : ℝ≥0 => walkK Y n ω t) = fun k a => Y k ω a := by
  funext k a
  unfold Rn
  simp only
  rw [tq_coe, tq_coe, walkK_grid, walkK_grid, Finset.sum_range_succ]
  have := NN_pos n
  field_simp
  ring

lemma sum_Rn {K : ℕ} (n : ℕ) (g : ℝ≥0 → Fin K → ℝ) (m : ℕ) (a : Fin K) :
    (∑ i ∈ range m, Rn n g i a) / NN n = g (tq n m) a - g (tq n 0) a := by
  unfold Rn
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => g (tq n k) a)]
  have := NN_pos n
  field_simp

theorem IsStd.strong {K : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → Fin K → ℝ} (hY : IsStd P Y) :
    ∃ (Ωf : Type) (_ : MeasurableSpace Ωf) (Q : Measure Ωf) (S : ℕ → Ωf → ℕ → Fin K → ℝ)
      (Wf : Fin K → ℝ≥0 → Ωf → ℝ),
      IsProbabilityMeasure Q ∧ (∀ n, Measurable (S n)) ∧
      (∀ n, Q.map (S n) = P.map (fun ω k => Y k ω)) ∧
      (∀ a, IsBrownianReal (Wf a) Q) ∧ (∀ a t, Measurable (Wf a t)) ∧
      (∀ a ω, Continuous fun t => Wf a t ω) ∧
      iIndepFun (fun a ω (t : ℝ≥0) => Wf a t ω) Q ∧
      (∀ᵐ ω ∂Q, ∀ U : ℝ≥0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ u : ℝ≥0, u ≤ U → ∀ a,
        |(∑ i ∈ range ⌊NN n ^ 2 * u⌋₊, S n ω i a) / NN n - Wf a u ω| < ε) := by
  classical
  obtain ⟨Ω', _, P', W, hP', hW, hWm, hWc, hWind, hcc⟩ := hY.coupling
  obtain ⟨Ω'', _, P'', Yc, Ylim, hP'', hYc, hYlim, hcad, hconv⟩ := hcc
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hYc
  set xpath : Ω' → ℝ≥0 → Fin K → ℝ := fun ω t a => W a t ω with hxpath
  have hxm : Measurable xpath :=
    measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun a => hWm a t
  have hxc : ∀ ω, Continuous (xpath ω) := fun ω => continuous_pi fun a => hWc a ω
  have hYlim' : IdentDistrib (fun ω (t : ℝ≥0) => Ylim ω t) xpath P'' P' := by
    have e : (fun ω (t : ℝ≥0) => (fun ω t a => W a (Real.toNNReal t) ω) ω (t : ℝ)) = xpath := by
      funext ω t a; simp [xpath]
    rw [← e]; exact hYlim
  set Lp : Ω'' → ℝ≥0 → Fin K → ℝ := fun ω t => Ylim ω t with hLp
  have hLae := hYlim'.aemeasurable_fst
  set Lm := hLae.mk Lp
  have hLm : Measurable Lm := hLae.measurable_mk
  have hLeq : Lp =ᵐ[P''] Lm := hLae.ae_eq_mk
  have hmapL : P''.map Lm = P'.map xpath := by
    rw [← Measure.map_congr hLeq]; exact hYlim'.map_eq
  -- good set
  set G : Set Ω'' := Lm ⁻¹' {g | UCD g} with hG
  have hGm : MeasurableSet G := hLm measurableSet_UCD
  have hGae : ∀ᵐ ω ∂P'', ω ∈ G := by
    rw [ae_iff]
    show P'' Gᶜ = 0
    have : P'' Gᶜ = (P''.map Lm) {g | UCD g}ᶜ := by
      rw [Measure.map_apply hLm measurableSet_UCD.compl]; rfl
    rw [this, hmapL, Measure.map_apply hxm measurableSet_UCD.compl]
    have : xpath ⁻¹' {g | UCD g}ᶜ = ∅ := by
      ext ω; simp [UCD_of_continuous (hxc ω)]
    rw [this, measure_empty]
  -- continuous version
  set Wp : Ω'' → ℝ≥0 → Fin K → ℝ := fun ω => if ω ∈ G then ext (Lm ω) else 0 with hWp
  have hWpc : ∀ ω, Continuous (Wp ω) := by
    intro ω
    by_cases h : ω ∈ G
    · simp only [hWp, h, if_true]; exact ext_continuous h
    · simp only [hWp, h, if_false]; exact continuous_const
  have hWpm : Measurable Wp := by
    refine measurable_pi_lambda _ fun t => ?_
    have hf : ∀ L, Measurable (fun ω => if ω ∈ G then Lm ω (qd L t) else 0) := fun L =>
      Measurable.ite hGm ((measurable_pi_apply _).comp hLm) measurable_const
    refine measurable_of_tendsto_metrizable hf ?_
    rw [tendsto_pi_nhds]; intro ω
    by_cases h : ω ∈ G
    · simp only [hWp, h, if_true]; exact ext_tendsto h t
    · simp only [hWp, h, if_false]; exact tendsto_const_nhds
  have hWpae : ∀ᵐ ω ∂P'', Wp ω = Lm ω := by
    filter_upwards [hGae, hLeq, hconv] with ω hGω hL hc
    simp only [hWp, hGω, if_true]
    funext t
    refine ext_eq hGω t ?_
    rw [← hL]
    have h1 : ContinuousWithinAt (Ylim ω) (Set.Ici (t : ℝ)) t :=
      rightCont_of_unif t.2 (fun n i => (hcad n ω i).1 t t.2) (hc (t + 1) (by positivity))
    exact h1.comp NNReal.continuous_coe.continuousWithinAt
      (fun s hs => NNReal.coe_le_coe.2 hs)
  have hmapW : P''.map Wp = P'.map xpath := by
    rw [Measure.map_congr hWpae, hmapL]
  -- prelimit paths
  have hYm : ∀ n, ∃ g : Ω'' → ℝ≥0 → Fin K → ℝ, Measurable g ∧
      (n0 ≤ n → (fun ω (t : ℝ≥0) => Yc n ω t) =ᵐ[P''] g) := by
    intro n
    by_cases h : n0 ≤ n
    · exact ⟨_, (hn0 n h).aemeasurable_fst.measurable_mk,
        fun _ => (hn0 n h).aemeasurable_fst.ae_eq_mk⟩
    · exact ⟨fun _ => 0, measurable_const, fun h' => absurd h' h⟩
  choose Ym hYmm hYmae using hYm
  have hwalkm : ∀ n, Measurable (fun ω (t : ℝ≥0) => walkK Y n ω t) := fun n =>
    measurable_pi_lambda _ fun t => measurable_walkK hY n t
  have hsteps : Measurable (fun ω k => Y k ω) := measurable_pi_lambda _ fun k => hY.meas k
  -- final space
  refine ⟨Ω'' × Ω, inferInstance, P''.prod P,
    fun n p => if n < n0 then (fun k => Y k p.2) else Rn n (Ym n p.1),
    fun a t p => Wp p.1 t a, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases h : n < n0
    · simp only [h, if_true]; exact hsteps.comp measurable_snd
    · simp only [h, if_false]; exact (measurable_Rn n).comp ((hYmm n).comp measurable_fst)
  · intro n
    by_cases h : n < n0
    · simp only [h, if_true]
      rw [show (fun p : Ω'' × Ω => fun k => Y k p.2) = (fun ω k => Y k ω) ∘ Prod.snd from rfl,
        ← Measure.map_map hsteps measurable_snd, Measure.map_snd_prod]
      simp
    · simp only [h, if_false]
      have hn : n0 ≤ n := by omega
      rw [show (fun p : Ω'' × Ω => Rn n (Ym n p.1)) = (Rn n ∘ Ym n) ∘ Prod.fst from rfl,
        ← Measure.map_map ((measurable_Rn n).comp (hYmm n)) measurable_fst,
        Measure.map_fst_prod]
      simp only [measure_univ, one_smul]
      rw [← Measure.map_map (measurable_Rn n) (hYmm n), ← Measure.map_congr (hYmae n hn),
        (hn0 n hn).map_eq, Measure.map_map (measurable_Rn n) (hwalkm n)]
      congr 1
      funext ω
      exact Rn_walk Y n ω
  · have hmap1 : (P''.prod P).map (fun p => Wp p.1) = P'.map xpath := by
      rw [show (fun p : Ω'' × Ω => Wp p.1) = Wp ∘ Prod.fst from rfl,
        ← Measure.map_map hWpm measurable_fst, Measure.map_fst_prod]
      simp [hmapW]
    have ht := law_transfer (Q₁ := P''.prod P) (Q₂ := P') (fun p => Wp p.1) xpath
      (hWpm.comp measurable_fst) hxm hmap1 (fun a => (hW a).toIsPreBrownianReal) hWind
    intro a
    exact { toIsPreBrownianReal := ht.1 a
            cont := Eventually.of_forall fun p => continuous_apply a |>.comp (hWpc p.1) }
  · intro a t
    exact ((measurable_pi_apply a).comp (measurable_pi_apply t)).comp (hWpm.comp measurable_fst)
  · intro a p
    exact (continuous_apply a).comp (hWpc p.1)
  · have hmap1 : (P''.prod P).map (fun p => Wp p.1) = P'.map xpath := by
      rw [show (fun p : Ω'' × Ω => Wp p.1) = Wp ∘ Prod.fst from rfl,
        ← Measure.map_map hWpm measurable_fst, Measure.map_fst_prod]
      simp [hmapW]
    exact (law_transfer (Q₁ := P''.prod P) (Q₂ := P') (fun p => Wp p.1) xpath
      (hWpm.comp measurable_fst) hxm hmap1 (fun a => (hW a).toIsPreBrownianReal) hWind).2
  · -- convergence
    have hmap1 : (P''.prod P).map (fun p => Wp p.1) = P'.map xpath := by
      rw [show (fun p : Ω'' × Ω => Wp p.1) = Wp ∘ Prod.fst from rfl,
        ← Measure.map_map hWpm measurable_fst, Measure.map_fst_prod]
      simp [hmapW]
    have ht := law_transfer (Q₁ := P''.prod P) (Q₂ := P') (fun p => Wp p.1) xpath
      (hWpm.comp measurable_fst) hxm hmap1 (fun a => (hW a).toIsPreBrownianReal) hWind
    have h0 : ∀ᵐ p ∂(P''.prod P), ∀ a, Wp p.1 0 a = 0 :=
      ae_all_iff.2 fun a => (ht.1 a).eval_zero_ae_eq_zero
    have hgood : ∀ᵐ ω ∂P'', (∀ t : ℝ, 0 ≤ t → Tendsto (fun n =>
        BellWilliams2001.ThresholdPolicy.supDist (Yc n ω) (Ylim ω) t) atTop (𝓝 0)) ∧
        Lp ω = Lm ω ∧ Wp ω = Lm ω ∧
        ∀ n, n0 ≤ n → (fun (t : ℝ≥0) => Yc n ω t) = Ym n ω := by
      have hYe : ∀ n, ∀ᵐ ω ∂P'', n0 ≤ n → (fun (t : ℝ≥0) => Yc n ω t) = Ym n ω := by
        intro n
        by_cases h : n0 ≤ n
        · filter_upwards [hYmae n h] with ω hω _ using hω
        · exact Eventually.of_forall fun ω h' => absurd h' h
      filter_upwards [hconv, hLeq, hWpae, ae_all_iff.2 hYe] with ω h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hgood' := Measure.quasiMeasurePreserving_fst (μ := P'') (ν := P) |>.ae hgood
    filter_upwards [hgood', h0] with p ⟨hc, hL, hWe, hYe⟩ hz
    intro U ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ≥0)) (b := U)).uniformContinuousOn_of_continuous
        (hWpc p.1).continuousOn) (ε / 4) (by positivity)
    have hN2 : ∀ᶠ n in atTop, 1 / NN n ^ 2 < δ := by
      have : Tendsto (fun n => 1 / NN n ^ 2) atTop (𝓝 0) := by
        have := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (two_ne_zero)).comp tendsto_NN)
        simp only [one_div]; exact this
      exact this.eventually (gt_mem_nhds hδ)
    have hun := eventually_unif (hc U U.2) (by positivity : 0 < ε / 4)
    filter_upwards [hN2, hun, eventually_ge_atTop n0] with n hn1 hn2 hn3 u hu a
    have hnl : ¬ n < n0 := not_lt.2 hn3
    simp only [hnl, if_false]
    rw [sum_Rn, ← hYe n hn3]
    have hlim : ∀ t : ℝ≥0, Ylim p.1 t = Wp p.1 t := fun t => congrFun (hL.trans hWe.symm) t
    have hNp := NN_pos n
    set m := ⌊NN n ^ 2 * u⌋₊ with hm
    have hs1 : (tq n m : ℝ) ≤ u := by
      rw [tq_coe, div_le_iff₀ (by positivity), mul_comm]
      exact Nat.floor_le (by positivity)
    have hs2 : (u : ℝ) - tq n m < 1 / NN n ^ 2 := by
      rw [tq_coe]
      have := Nat.lt_floor_add_one (NN n ^ 2 * u)
      rw [← hm] at this
      have e : (u : ℝ) = NN n ^ 2 * u / NN n ^ 2 := by field_simp
      rw [e, ← sub_div, div_lt_div_iff_of_pos_right (by positivity)]
      linarith
    have ht0 : tq n 0 = 0 := by simp [tq]
    have hA := hn2 (tq n m) ⟨(tq n m).2, hs1.trans hu⟩ a
    have hC := hn2 0 ⟨le_rfl, U.2⟩ a
    have hB : |Wp p.1 (tq n m) a - Wp p.1 u a| < ε / 4 := by
      have hd : dist (tq n m) u < δ := by
        rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      have := hδ' (tq n m) ⟨bot_le, (NNReal.coe_le_coe.1 hs1).trans hu⟩ u ⟨bot_le, hu⟩ hd
      rw [dist_eq_norm] at this
      exact lt_of_le_of_lt (by simpa using norm_le_pi_norm (Wp p.1 (tq n m) - Wp p.1 u) a) this
    have hl1 := congrFun (hlim (tq n m)) a
    have hl0 : Ylim p.1 0 a = 0 := by
      have := congrFun (hlim 0) a; simp only [NNReal.coe_zero] at this; rw [this]; exact hz a
    rw [ht0]
    simp only [NNReal.coe_zero]
    rw [hl1] at hA
    rw [hl0, sub_zero] at hC
    rw [abs_lt] at hA hB hC ⊢
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2]

end K2b

end


/-! ## Part L -/
section
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped NNReal ENNReal Topology

namespace K2b

lemma whit (p q s : ℝ) (hQ : ∀ x y : ℝ, 0 ≤ p * x ^ 2 + 2 * q * x * y + s * y ^ 2) :
    ∃ M A B : Matrix (Fin 2) (Fin 2) ℝ, M * Mᵀ = !![p, q; q, s] ∧
      A * !![p, q; q, s] * Aᵀ + B * Bᵀ = 1 ∧ M * B = 0 ∧
      (M * A - 1) * !![p, q; q, s] * (M * A - 1)ᵀ = 0 := by
  have hp0 : 0 ≤ p := by simpa using hQ 1 0
  have hs0 : 0 ≤ s := by simpa using hQ 0 1
  rcases hp0.lt_or_eq with ppos | pz
  · have hd0 : 0 ≤ s - q ^ 2 / p := by
      have := hQ (-q) p
      have h2 : 0 ≤ p * (s * p - q ^ 2) := by nlinarith
      have h3 : 0 ≤ s * p - q ^ 2 := nonneg_of_mul_nonneg_right (by linarith) ppos
      rw [sub_nonneg, div_le_iff₀ ppos]; linarith
    obtain ⟨a, ha0, rfl⟩ : ∃ a : ℝ, 0 < a ∧ p = a ^ 2 :=
      ⟨√p, Real.sqrt_pos.2 ppos, (Real.sq_sqrt ppos.le).symm⟩
    rcases hd0.lt_or_eq with dpos | dz
    · obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ s - q ^ 2 / a ^ 2 = b ^ 2 :=
        ⟨√(s - q ^ 2 / a ^ 2), Real.sqrt_pos.2 dpos, (Real.sq_sqrt dpos.le).symm⟩
      obtain rfl : s = q ^ 2 / a ^ 2 + b ^ 2 := by linarith
      have ha : a ≠ 0 := ha0.ne'
      have hb' : b ≠ 0 := hb0.ne'
      refine ⟨!![a, 0; q / a, b], !![1 / a, 0; -q / (a ^ 2 * b), 1 / b], 0, ?_, ?_, ?_, ?_⟩
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
      · simp
      · have : !![a, 0; q / a, b] * !![1 / a, 0; -q / (a ^ 2 * b), 1 / b] = 1 := by (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
        rw [this]; simp
    · obtain rfl : s = q ^ 2 / a ^ 2 := by linarith
      have ha : a ≠ 0 := ha0.ne'
      refine ⟨!![a, 0; q / a, 0], !![1 / a, 0; 0, 0], !![0, 0; 0, 1], ?_, ?_, ?_, ?_⟩
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
  · subst pz
    have hq0 : q = 0 := by
      by_contra hqn
      have := hQ (-(s + 1) / (2 * q)) 1
      have e : 2 * q * (-(s + 1) / (2 * q)) = -(s + 1) := by field_simp
      simp only [zero_mul, zero_add, mul_one, one_pow] at this
      rw [e] at this; linarith
    subst hq0
    rcases hs0.lt_or_eq with spos | sz
    · obtain ⟨b, hb0, rfl⟩ : ∃ b : ℝ, 0 < b ∧ s = b ^ 2 :=
        ⟨√s, Real.sqrt_pos.2 spos, (Real.sq_sqrt spos.le).symm⟩
      have hb' : b ≠ 0 := hb0.ne'
      refine ⟨!![0, 0; 0, b], !![0, 0; 0, 1 / b], !![1, 0; 0, 0], ?_, ?_, ?_, ?_⟩
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
    · subst sz
      refine ⟨0, 0, 1, ?_, ?_, ?_, ?_⟩
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))
      · simp
      · (ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply, Fin.reduceEq, if_true, if_false, ne_eq, not_false_eq_true] <;> (try field_simp) <;> (try ring))

lemma expMeasure_one_eq : expMeasure 1 = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun x => ((Real.exp (-x)).toNNReal : ℝ≥0∞)) := by
  rw [← withDensity_indicator measurableSet_Ioi]
  unfold expMeasure gammaMeasure
  apply withDensity_congr_ae
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [h0] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · rw [gammaPDF_of_neg h, Set.indicator_of_notMem (by simp; linarith)]
  · rw [gammaPDF_of_nonneg h.le, Set.indicator_of_mem (by simpa using h)]
    simp [Real.Gamma_one]
    rfl

lemma exp_moment (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (expMeasure 1) ∧
    ∫ x, x ^ k ∂expMeasure 1 = k.factorial := by
  have hf : Measurable (fun x : ℝ => (Real.exp (-x)).toNNReal) := by fun_prop
  have hconv : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ k) (Set.Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
    refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  have he : ∀ x : ℝ, ((Real.exp (-x)).toNNReal : ℝ) = Real.exp (-x) := fun x =>
    Real.coe_toNNReal _ (Real.exp_pos _).le
  rw [expMeasure_one_eq]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul hf]
    refine (hconv.congr_fun (fun x _ => ?_) measurableSet_Ioi)
    simp [he, NNReal.smul_def]
  · rw [integral_withDensity_eq_integral_smul hf]
    have : ∫ x in Set.Ioi 0, (Real.exp (-x)).toNNReal • x ^ k =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((k + 1 : ℝ) - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      simp [he, NNReal.smul_def, Real.rpow_natCast]
    rw [this, ← Real.Gamma_eq_integral (by positivity), Real.Gamma_nat_eq_factorial]

end K2b

end


/-! ## Part M -/
section
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped NNReal ENNReal Topology

namespace K2b

/-- replacement vector. -/
noncomputable def ξf (r : Fin 2) (k : ℕ × ℕ) (a : Fin 2) : ℝ :=
  (if a = 0 then (k.1 : ℝ) else (k.2 : ℝ)) - (if a = r then 1 else 0)

section
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]

noncomputable def mb (r a : Fin 2) : ℝ := ∫ k, ξf r k a ∂ρ r

noncomputable def ξc (r : Fin 2) (k : ℕ × ℕ) (a : Fin 2) : ℝ := ξf r k a - mb ρ r a

noncomputable def Cv (r : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => ∫ k, ξc ρ r k a * ξc ρ r k b ∂ρ r

lemma measurable_ξf (r : Fin 2) (a : Fin 2) : Measurable (fun k : ℕ × ℕ => ξf r k a) :=
  measurable_of_countable _

variable (hsecond : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ) ^ 2) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ) ^ 2) (ρ i))
include hsecond

lemma memLp_ξf (r a : Fin 2) : MemLp (fun k => ξf r k a) 2 (ρ r) := by
  have h1 : MemLp (fun k : ℕ × ℕ => (k.1 : ℝ)) 2 (ρ r) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 (hsecond r).1
  have h2 : MemLp (fun k : ℕ × ℕ => (k.2 : ℝ)) 2 (ρ r) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 (hsecond r).2
  unfold ξf
  by_cases ha : a = 0
  · simp only [ha, if_true]; exact h1.sub (memLp_const _)
  · simp only [ha, if_false]; exact h2.sub (memLp_const _)

lemma memLp_ξc (r a : Fin 2) : MemLp (fun k => ξc ρ r k a) 2 (ρ r) :=
  (memLp_ξf ρ hsecond r a).sub (memLp_const _)

lemma integral_ξc (r a : Fin 2) : ∫ k, ξc ρ r k a ∂ρ r = 0 := by
  unfold ξc
  rw [integral_sub ((memLp_ξf ρ hsecond r a).integrable one_le_two) (integrable_const _)]
  simp [mb]

lemma Cv_eq (r a b : Fin 2) :
    Cv ρ r a b = ∫ k, ξf r k a * ξf r k b ∂ρ r - mb ρ r a * mb ρ r b := by
  simp only [Cv, Matrix.of_apply, ξc]
  have ha := (memLp_ξf ρ hsecond r a).integrable one_le_two
  have hb := (memLp_ξf ρ hsecond r b).integrable one_le_two
  have hab := (memLp_ξf ρ hsecond r a).integrable_mul (memLp_ξf ρ hsecond r b)
  have e : ∀ k, (ξf r k a - mb ρ r a) * (ξf r k b - mb ρ r b) =
      ξf r k a * ξf r k b - mb ρ r b * ξf r k a - mb ρ r a * ξf r k b +
        mb ρ r a * mb ρ r b := by intro k; ring
  simp_rw [e]
  have i1 : Integrable (fun k => ξf r k a * ξf r k b) (ρ r) := hab
  have i2 : Integrable (fun k => ξf r k a * ξf r k b - mb ρ r b * ξf r k a) (ρ r) :=
    hab.sub (ha.const_mul _)
  have i3 : Integrable (fun k => ξf r k a * ξf r k b - mb ρ r b * ξf r k a -
      mb ρ r a * ξf r k b) (ρ r) := i2.sub (hb.const_mul _)
  rw [integral_add i3 (integrable_const _), integral_sub i2 (hb.const_mul _),
    integral_sub i1 (ha.const_mul _), integral_const_mul, integral_const_mul]
  simp only [mb, integral_const, measure_univ, Measure.real, ENNReal.toReal_one, one_smul]
  ring

lemma Cv_whit (r : Fin 2) : ∃ M A B : Matrix (Fin 2) (Fin 2) ℝ, M * Mᵀ = Cv ρ r ∧
    A * Cv ρ r * Aᵀ + B * Bᵀ = 1 ∧ M * B = 0 ∧ (M * A - 1) * Cv ρ r * (M * A - 1)ᵀ = 0 := by
  have hC : Cv ρ r = !![Cv ρ r 0 0, Cv ρ r 0 1; Cv ρ r 0 1, Cv ρ r 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Cv, mul_comm]
  rw [hC]
  apply whit
  intro x y
  have hx := memLp_ξc ρ hsecond r 0
  have hy := memLp_ξc ρ hsecond r 1
  have hint : ∀ a b, Integrable (fun k => ξc ρ r k a * ξc ρ r k b) (ρ r) := fun a b =>
    (memLp_ξc ρ hsecond r a).integrable_mul (memLp_ξc ρ hsecond r b)
  have : Cv ρ r 0 0 * x ^ 2 + 2 * Cv ρ r 0 1 * x * y + Cv ρ r 1 1 * y ^ 2 =
      ∫ k, (x * ξc ρ r k 0 + y * ξc ρ r k 1) ^ 2 ∂ρ r := by
    have e : ∀ k, (x * ξc ρ r k 0 + y * ξc ρ r k 1) ^ 2 =
        x ^ 2 * (ξc ρ r k 0 * ξc ρ r k 0) + 2 * x * y * (ξc ρ r k 0 * ξc ρ r k 1) +
          y ^ 2 * (ξc ρ r k 1 * ξc ρ r k 1) := by intro k; ring
    simp_rw [e]
    have j1 : Integrable (fun k => x ^ 2 * (ξc ρ r k 0 * ξc ρ r k 0)) (ρ r) :=
      (hint 0 0).const_mul _
    have j2 : Integrable (fun k => 2 * x * y * (ξc ρ r k 0 * ξc ρ r k 1)) (ρ r) :=
      (hint 0 1).const_mul _
    have j3 : Integrable (fun k => y ^ 2 * (ξc ρ r k 1 * ξc ρ r k 1)) (ρ r) :=
      (hint 1 1).const_mul _
    have j12 : Integrable (fun k => x ^ 2 * (ξc ρ r k 0 * ξc ρ r k 0) +
      2 * x * y * (ξc ρ r k 0 * ξc ρ r k 1)) (ρ r) := j1.add j2
    rw [integral_add j12 j3, integral_add j1 j2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [Cv, Matrix.of_apply]; ring
  rw [this]
  exact integral_nonneg fun k => sq_nonneg _

end

end K2b

end


/-! ## Part N -/
section
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped NNReal ENNReal Topology

namespace K2b

instance instProbExp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

lemma integral_sum_lin {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
    (α : ι → ℝ) (φ : ι → X → ℝ) (hφ : ∀ j, Integrable (φ j) μ) :
    ∫ x, ∑ j, α j * φ j x ∂μ = ∑ j, α j * ∫ x, φ j x ∂μ := by
  rw [integral_finset_sum _ fun j _ => (hφ j).const_mul _]
  simp_rw [integral_const_mul]

lemma integral_sum_mul_sum {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
    [IsFiniteMeasure μ] (α β : ι → ℝ) (φ : ι → X → ℝ) (hφ : ∀ j, MemLp (φ j) 2 μ) :
    ∫ x, (∑ j, α j * φ j x) * (∑ j, β j * φ j x) ∂μ =
      ∑ j, ∑ j', α j * β j' * ∫ x, φ j x * φ j' x ∂μ := by
  have e : ∀ x, (∑ j, α j * φ j x) * (∑ j, β j * φ j x) =
      ∑ j, ∑ j', α j * β j' * (φ j x * φ j' x) := by
    intro x; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_; ring
  simp_rw [e]
  rw [integral_finset_sum (s := Finset.univ)
    (f := fun j x => ∑ j', α j * β j' * (φ j x * φ j' x)) (fun j _ => ?_)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum (s := Finset.univ)
      (f := fun j' x => α j * β j' * (φ j x * φ j' x)) (fun j' _ => ?_)]
    · simp_rw [integral_const_mul]
    · exact ((hφ j).integrable_mul (hφ j')).const_mul _
  · exact integrable_finset_sum _ fun j' _ => ((hφ j).integrable_mul (hφ j')).const_mul _

/-- Gaussian noise vector. -/
noncomputable abbrev Gm : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => gaussianReal 0 1

lemma gauss_memLp (b : Fin 2) : MemLp (fun η : Fin 2 → ℝ => η b) 2 Gm :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ b)

lemma gauss_mean (b : Fin 2) : ∫ η, η b ∂Gm = 0 := by
  rw [show (∫ η, η b ∂Gm) = ∫ x, x ∂(Gm.map (fun η : Fin 2 → ℝ => η b)) from
    (integral_map (φ := fun η : Fin 2 → ℝ => η b) (f := fun x : ℝ => x)
      (measurable_pi_apply b).aemeasurable aestronglyMeasurable_id).symm]
  rw [(measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) b).map_eq,
    integral_id_gaussianReal]

lemma gauss_cov (a b : Fin 2) : ∫ η, η a * η b ∂Gm = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    rw [show (∫ η, η a * η a ∂Gm) = ∫ x, x * x ∂(Gm.map (fun η : Fin 2 → ℝ => η a)) from
      (integral_map (φ := fun η : Fin 2 → ℝ => η a) (f := fun x : ℝ => x * x)
        (measurable_pi_apply a).aemeasurable
        (measurable_id.mul measurable_id).aestronglyMeasurable).symm]
    rw [(measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) a).map_eq]
    have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id)
      aemeasurable_id (integral_id_gaussianReal)
    rw [variance_id_gaussianReal] at h
    simp only [id, NNReal.coe_one] at h
    simp_rw [← sq]; linarith
  · simp only [hab, if_false]
    have hI := (iIndepFun_pi (μ := fun _ : Fin 2 => gaussianReal 0 1)
      (X := fun _ (x : ℝ) => x) (fun _ => aemeasurable_id)).indepFun hab
    have := hI.integral_mul_eq_mul_integral (measurable_pi_apply a).aestronglyMeasurable
      (measurable_pi_apply b).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, gauss_mean, zero_mul]

abbrev Rsp := ℝ × ((ℕ × ℕ) × (Fin 2 → ℝ))

section
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]
  (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)

noncomputable def μr (r : Fin 2) : Measure Rsp := (expMeasure 1).prod ((ρ r).prod Gm)

instance (r : Fin 2) : IsProbabilityMeasure (μr ρ r) := by unfold μr; infer_instance

noncomputable def Vf (r : Fin 2) (y : Rsp) (c : Fin 2) : ℝ :=
  ∑ a, A r c a * ξc ρ r y.2.1 a + ∑ b, B r c b * y.2.2 b

noncomputable def gfun (r : Fin 2) (c : Fin 3) (y : Rsp) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) (y.1 - 1) (fun c' => Vf ρ A B r y c') c

lemma measurable_Vf (r c : Fin 2) : Measurable (fun y : Rsp => Vf ρ A B r y c) := by
  unfold Vf
  refine (Finset.measurable_sum _ fun a _ => measurable_const.mul ?_).add
    (Finset.measurable_sum _ fun b _ => measurable_const.mul ?_)
  · exact (measurable_of_countable (fun k : ℕ × ℕ => ξc ρ r k a)).comp
      (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply b).comp (measurable_snd.comp measurable_snd)

lemma measurable_gfun (r : Fin 2) (c : Fin 3) : Measurable (gfun ρ A B r c) := by
  cases c using Fin.cases with
  | zero => exact measurable_fst.sub_const 1
  | succ c => exact measurable_Vf ρ A B r c

variable (hsecond : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ) ^ 2) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ) ^ 2) (ρ i))
include hsecond

/-- basis functions on `(ℕ × ℕ) × (Fin 2 → ℝ)`. -/
noncomputable def φb (r : Fin 2) : Fin 2 ⊕ Fin 2 → (ℕ × ℕ) × (Fin 2 → ℝ) → ℝ
  | Sum.inl a => fun z => ξc ρ r z.1 a
  | Sum.inr b => fun z => z.2 b

omit hsecond in
lemma Vf_eq (r : Fin 2) (y : Rsp) (c : Fin 2) :
    Vf ρ A B r y c = ∑ j, (Sum.elim (A r c) (B r c) j) * φb ρ r j y.2 := by
  rw [Fintype.sum_sum_type]; rfl

lemma φb_memLp (r : Fin 2) (j : Fin 2 ⊕ Fin 2) : MemLp (φb ρ r j) 2 ((ρ r).prod Gm) := by
  cases j with
  | inl a => exact (memLp_ξc ρ hsecond r a).comp_measurePreserving (measurePreserving_fst)
  | inr b => exact (gauss_memLp b).comp_measurePreserving (measurePreserving_snd)

lemma φb_mean (r : Fin 2) (j : Fin 2 ⊕ Fin 2) : ∫ z, φb ρ r j z ∂((ρ r).prod Gm) = 0 := by
  cases j with
  | inl a =>
    simp only [φb]
    rw [integral_fun_fst (fun k => ξc ρ r k a), integral_ξc ρ hsecond]; simp
  | inr b =>
    simp only [φb]
    rw [integral_fun_snd (fun η : Fin 2 → ℝ => η b), gauss_mean]; simp

lemma φb_cov (r : Fin 2) (j j' : Fin 2 ⊕ Fin 2) :
    ∫ z, φb ρ r j z * φb ρ r j' z ∂((ρ r).prod Gm) =
      match j, j' with
      | Sum.inl a, Sum.inl b => Cv ρ r a b
      | Sum.inr a, Sum.inr b => if a = b then 1 else 0
      | _, _ => 0 := by
  cases j with
  | inl a =>
    cases j' with
    | inl b =>
      simp only [φb]
      rw [integral_fun_fst (fun k => ξc ρ r k a * ξc ρ r k b)]; simp [Cv]
    | inr b =>
      simp only [φb]
      rw [integral_prod_mul (fun k => ξc ρ r k a) (fun η : Fin 2 → ℝ => η b),
        integral_ξc ρ hsecond, zero_mul]
  | inr a =>
    cases j' with
    | inl b =>
      simp only [φb]
      rw [show (∫ z : (ℕ × ℕ) × (Fin 2 → ℝ), z.2 a * ξc ρ r z.1 b ∂((ρ r).prod Gm)) =
          ∫ z : (ℕ × ℕ) × (Fin 2 → ℝ), ξc ρ r z.1 b * z.2 a ∂((ρ r).prod Gm) by
        congr 1; funext z; ring]
      rw [integral_prod_mul (fun k => ξc ρ r k b) (fun η : Fin 2 → ℝ => η a),
        integral_ξc ρ hsecond, zero_mul]
    | inr b =>
      simp only [φb]
      rw [integral_fun_snd (fun η : Fin 2 → ℝ => η a * η b), gauss_cov]; simp

omit hsecond in
lemma exp_facts : Integrable (fun x : ℝ => x) (expMeasure 1) ∧
    Integrable (fun x : ℝ => x ^ 2) (expMeasure 1) ∧
    ∫ x, x ∂expMeasure 1 = 1 ∧ ∫ x, x ^ 2 ∂expMeasure 1 = 2 := by
  obtain ⟨h1, h1'⟩ := exp_moment 1
  obtain ⟨h2, h2'⟩ := exp_moment 2
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1 h1'
  refine ⟨h1, h2, h1', ?_⟩
  rw [h2']; simp [Nat.factorial]

omit hsecond in
lemma exp_sub_one_memLp : MemLp (fun x : ℝ => x - 1) 2 (expMeasure 1) :=
  ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 exp_facts.2.1).sub
    (memLp_const 1)

omit hsecond in
lemma exp_sub_one_mean : ∫ x, (x - 1) ∂expMeasure 1 = 0 := by
  rw [integral_sub exp_facts.1 (integrable_const 1), exp_facts.2.2.1]; simp

omit hsecond in
lemma exp_sub_one_sq : ∫ x, (x - 1) * (x - 1) ∂expMeasure 1 = 1 := by
  have e : ∀ x : ℝ, (x - 1) * (x - 1) = x ^ 2 - 2 * x + 1 := fun x => by ring
  simp_rw [e]
  have i1 : Integrable (fun x : ℝ => x ^ 2 - 2 * x) (expMeasure 1) :=
    exp_facts.2.1.sub (exp_facts.1.const_mul 2)
  rw [integral_add i1 (integrable_const 1), integral_sub exp_facts.2.1 (exp_facts.1.const_mul 2),
    integral_const_mul, exp_facts.2.2.1, exp_facts.2.2.2]
  simp

lemma Vf_memLp' (r c : Fin 2) :
    MemLp (fun z : (ℕ × ℕ) × (Fin 2 → ℝ) => ∑ j, (Sum.elim (A r c) (B r c) j) * φb ρ r j z) 2
      ((ρ r).prod Gm) :=
  memLp_finsetSum _ fun j _ => (φb_memLp ρ hsecond r j).const_mul _

lemma gfun_memLp (r : Fin 2) (c : Fin 3) : MemLp (gfun ρ A B r c) 2 (μr ρ r) := by
  cases c using Fin.cases with
  | zero => exact exp_sub_one_memLp.comp_measurePreserving measurePreserving_fst
  | succ c =>
    have := (Vf_memLp' ρ A B hsecond r c).comp_measurePreserving
      (measurePreserving_snd (μ := expMeasure 1) (ν := (ρ r).prod Gm))
    refine this.congr_norm ?_ (Eventually.of_forall fun y => ?_)
    · exact (measurable_gfun ρ A B r c.succ).aestronglyMeasurable
    · simp only [gfun, Fin.cases_succ, Function.comp, Vf_eq]

lemma gfun_mean (r : Fin 2) (c : Fin 3) : ∫ y, gfun ρ A B r c y ∂μr ρ r = 0 := by
  cases c using Fin.cases with
  | zero =>
    simp only [gfun, Fin.cases_zero, μr]
    rw [integral_fun_fst (fun t : ℝ => t - 1), exp_sub_one_mean]; simp
  | succ c =>
    simp only [gfun, Fin.cases_succ, μr, Vf_eq]
    rw [integral_fun_snd (fun z : (ℕ × ℕ) × (Fin 2 → ℝ) =>
      ∑ j, (Sum.elim (A r c) (B r c) j) * φb ρ r j z),
      integral_sum_lin _ _ fun j => (φb_memLp ρ hsecond r j).integrable one_le_two]
    simp [φb_mean ρ hsecond]

lemma Vf_cov (r : Fin 2) (hAB : A r * Cv ρ r * (A r)ᵀ + B r * (B r)ᵀ = 1) (c c' : Fin 2) :
    ∫ z, (∑ j, (Sum.elim (A r c) (B r c) j) * φb ρ r j z) *
      (∑ j, (Sum.elim (A r c') (B r c') j) * φb ρ r j z) ∂((ρ r).prod Gm) =
        if c = c' then 1 else 0 := by
  rw [integral_sum_mul_sum _ _ _ (φb_memLp ρ hsecond r)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, φb_cov ρ hsecond]
  have h := congrFun (congrFun hAB c) c'
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.one_apply] at h
  simp only [Fin.sum_univ_two, Fin.isValue]
  rw [← h]
  simp only [Fin.isValue, one_ne_zero, zero_ne_one, if_true, if_false]
  ring

lemma gfun_cov (hAB : ∀ r, A r * Cv ρ r * (A r)ᵀ + B r * (B r)ᵀ = 1) (r : Fin 2)
    (c c' : Fin 3) :
    ∫ y, gfun ρ A B r c y * gfun ρ A B r c' y ∂μr ρ r = if c = c' then 1 else 0 := by
  cases c using Fin.cases with
  | zero =>
    cases c' using Fin.cases with
    | zero =>
      simp only [gfun, Fin.cases_zero, μr, if_true]
      rw [integral_fun_fst (fun t : ℝ => (t - 1) * (t - 1)), exp_sub_one_sq]; simp
    | succ c' =>
      simp only [gfun, Fin.cases_zero, Fin.cases_succ, μr, Vf_eq]
      rw [integral_prod_mul (fun t : ℝ => t - 1) (fun z : (ℕ × ℕ) × (Fin 2 → ℝ) =>
        ∑ j, (Sum.elim (A r c') (B r c') j) * φb ρ r j z), exp_sub_one_mean, zero_mul]
      rw [if_neg (Fin.succ_ne_zero c').symm]
  | succ c =>
    cases c' using Fin.cases with
    | zero =>
      simp only [gfun, Fin.cases_zero, Fin.cases_succ, μr, Vf_eq]
      simp_rw [mul_comm (∑ j, _ * _)]
      rw [integral_prod_mul (fun t : ℝ => t - 1) (fun z : (ℕ × ℕ) × (Fin 2 → ℝ) =>
        ∑ j, (Sum.elim (A r c) (B r c) j) * φb ρ r j z), exp_sub_one_mean, zero_mul]
      rw [if_neg (Fin.succ_ne_zero c)]
    | succ c' =>
      simp only [gfun, Fin.cases_succ, μr, Vf_eq]
      rw [integral_fun_snd (fun z : (ℕ × ℕ) × (Fin 2 → ℝ) =>
        (∑ j, (Sum.elim (A r c) (B r c) j) * φb ρ r j z) *
          (∑ j, (Sum.elim (A r c') (B r c') j) * φb ρ r j z)),
        Vf_cov ρ A B hsecond r (hAB r)]
      simp [Fin.succ_inj]

end

end K2b

end


/-! ## Part O -/
section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped NNReal ENNReal Topology

namespace K2b

/-- coordinate equivalence. -/
def e6 : Fin 2 × Fin 3 ≃ Fin 6 := finProdFinEquiv

section
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]
  (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)

noncomputable def P0 : Measure (ℕ → Fin 2 → Rsp) :=
  Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun r : Fin 2 => μr ρ r))

instance : IsProbabilityMeasure (P0 ρ) := by unfold P0; infer_instance

noncomputable def Fst (x : Fin 2 → Rsp) (j : Fin 6) : ℝ :=
  gfun ρ A B (e6.symm j).1 (e6.symm j).2 (x (e6.symm j).1)

lemma measurable_Fst : Measurable (Fst ρ A B) :=
  measurable_pi_lambda _ fun j => (measurable_gfun ρ A B _ _).comp (measurable_pi_apply _)

noncomputable def Yst (i : ℕ) (ω : ℕ → Fin 2 → Rsp) : Fin 6 → ℝ := Fst ρ A B (ω i)

lemma mp_eval_P0 (i : ℕ) :
    MeasurePreserving (fun ω : ℕ → Fin 2 → Rsp => ω i) (P0 ρ)
      (Measure.infinitePi (fun r : Fin 2 => μr ρ r)) :=
  measurePreserving_eval_infinitePi _ i

lemma integral_P0 (f : (Fin 2 → Rsp) → ℝ) (hf : Measurable f) :
    ∫ ω, f (ω 0) ∂P0 ρ = ∫ x, f x ∂Measure.infinitePi (fun r : Fin 2 => μr ρ r) := by
  rw [← (mp_eval_P0 ρ 0).map_eq, integral_map (mp_eval_P0 ρ 0).measurable.aemeasurable
    hf.aestronglyMeasurable]

lemma integral_coord (r : Fin 2) (f : Rsp → ℝ) (hf : Measurable f) :
    ∫ x, f (x r) ∂Measure.infinitePi (fun r : Fin 2 => μr ρ r) = ∫ y, f y ∂μr ρ r := by
  rw [← (measurePreserving_eval_infinitePi (fun r : Fin 2 => μr ρ r) r).map_eq,
    integral_map (measurable_pi_apply r).aemeasurable hf.aestronglyMeasurable]

variable (hsecond : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ) ^ 2) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ) ^ 2) (ρ i))

include hsecond in
lemma isStd_Yst (hAB : ∀ r, A r * Cv ρ r * (A r)ᵀ + B r * (B r)ᵀ = 1) :
    IsStd (P0 ρ) (Yst ρ A B) := by
  have hF := measurable_Fst ρ A B
  have hY : ∀ i, Measurable (Yst ρ A B i) := fun i => hF.comp (measurable_pi_apply i)
  have hcoordL2 : ∀ (r : Fin 2) (c : Fin 3), MemLp (fun x : Fin 2 → Rsp => gfun ρ A B r c (x r)) 2
      (Measure.infinitePi (fun r : Fin 2 => μr ρ r)) := fun r c =>
    (gfun_memLp ρ A B hsecond r c).comp_measurePreserving
      (measurePreserving_eval_infinitePi _ r)
  refine ⟨hY, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => Measure.infinitePi (fun r : Fin 2 => μr ρ r))
      (X := fun _ => Fst ρ A B) (fun _ => hF)
  · intro k
    refine ⟨(hY k).aemeasurable, (hY 0).aemeasurable, ?_⟩
    have e : ∀ i, (P0 ρ).map (Yst ρ A B i) =
        (Measure.infinitePi (fun r : Fin 2 => μr ρ r)).map (Fst ρ A B) := by
      intro i
      rw [show Yst ρ A B i = Fst ρ A B ∘ (fun ω => ω i) from rfl,
        ← Measure.map_map hF (measurable_pi_apply i), (mp_eval_P0 ρ i).map_eq]
    rw [e, e]
  · intro a
    exact (hcoordL2 _ _).comp_measurePreserving (mp_eval_P0 ρ 0)
  · intro a
    show ∫ ω, Fst ρ A B (ω 0) a ∂P0 ρ = 0
    rw [integral_P0 ρ (fun x => Fst ρ A B x a) ((measurable_pi_apply a).comp hF)]
    simp only [Fst]
    rw [integral_coord ρ _ _ (measurable_gfun ρ A B _ _), gfun_mean ρ A B hsecond]
  · intro a b
    show ∫ ω, Fst ρ A B (ω 0) a * Fst ρ A B (ω 0) b ∂P0 ρ = _
    rw [integral_P0 ρ (fun x => Fst ρ A B x a * Fst ρ A B x b)
      (((measurable_pi_apply a).comp hF).mul ((measurable_pi_apply b).comp hF))]
    simp only [Fst]
    obtain ⟨⟨r, c⟩, rfl⟩ := e6.surjective a
    obtain ⟨⟨r', c'⟩, rfl⟩ := e6.surjective b
    simp only [Equiv.symm_apply_apply]
    by_cases hr : r = r'
    · subst hr
      rw [integral_coord ρ r (fun y => gfun ρ A B r c y * gfun ρ A B r c' y)
        ((measurable_gfun ρ A B r c).mul (measurable_gfun ρ A B r c')),
        gfun_cov ρ A B hsecond hAB]
      simp [e6.injective.eq_iff]
    · have hmap := Measure.infinitePi_map_eval_prod (P := fun r : Fin 2 => μr ρ r) hr
      rw [show (∫ x, gfun ρ A B r c (x r) * gfun ρ A B r' c' (x r') ∂Measure.infinitePi
          (fun r : Fin 2 => μr ρ r)) = ∫ z, gfun ρ A B r c z.1 * gfun ρ A B r' c' z.2 ∂
          (Measure.infinitePi (fun r : Fin 2 => μr ρ r)).map (fun x => (x r, x r')) by
        rw [integral_map (by fun_prop) (by
          exact ((measurable_gfun ρ A B r c).comp measurable_fst).mul
            ((measurable_gfun ρ A B r' c').comp measurable_snd) |>.aestronglyMeasurable)]]
      rw [hmap, integral_prod_mul (gfun ρ A B r c) (gfun ρ A B r' c'),
        gfun_mean ρ A B hsecond, zero_mul]
      have : e6 (r, c) ≠ e6 (r', c') := fun h => hr (congrArg Prod.fst (e6.injective h))
      simp [this]

/-- the drivers. -/
def drv (ω : ℕ → Fin 2 → Rsp) (p : Fin 2 × ℕ) : ℝ × (ℕ × ℕ) :=
  ((ω p.2 p.1).1, (ω p.2 p.1).2.1)

lemma measurable_drv : Measurable drv := by
  unfold drv; fun_prop

lemma drv_law : (P0 ρ).map drv =
    Measure.infinitePi (fun p : Fin 2 × ℕ => (expMeasure 1).prod (ρ p.1)) := by
  set proj : Rsp → ℝ × (ℕ × ℕ) := fun y => (y.1, y.2.1) with hproj
  have hpm : Measurable proj := by fun_prop
  have hind := iIndepFun_uncurry_infinitePi' (μ := fun (_ : ℕ) (r : Fin 2) => μr ρ r)
    (X := fun _ _ y => proj y) (fun _ _ => hpm)
  have hind' := hind.precomp (g := Prod.swap) Prod.swap_injective
  have hm : ∀ p : Fin 2 × ℕ, Measurable (fun ω : ℕ → Fin 2 → Rsp => proj (ω p.2 p.1)) :=
    fun p => hpm.comp ((measurable_pi_apply p.1).comp (measurable_pi_apply p.2))
  simp only [Prod.fst_swap, Prod.snd_swap] at hind'
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm] at hind'
  unfold P0
  have e1 : drv = fun ω (p : Fin 2 × ℕ) => proj (ω p.2 p.1) := rfl
  rw [e1]
  convert hind' using 2
  funext p
  have hμ : (μr ρ p.1).map proj = (expMeasure 1).prod (ρ p.1) := by
    unfold μr
    rw [show proj = Prod.map id Prod.fst from rfl, ← Measure.map_prod_map _ _ measurable_id
      measurable_fst, Measure.map_id, Measure.map_fst_prod]
    simp
  rw [← hμ, show (fun ω : ℕ → Fin 2 → Rsp => proj (ω p.2 p.1)) =
      proj ∘ (fun x : Fin 2 → Rsp => x p.1) ∘ (fun ω : ℕ → Fin 2 → Rsp => ω p.2) from rfl,
    ← Measure.map_map hpm ((measurable_pi_apply p.1).comp (measurable_pi_apply p.2)),
    ← Measure.map_map (measurable_pi_apply p.1) (measurable_pi_apply p.2),
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

end

end K2b

end


/-! ## Part P -/
section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped NNReal ENNReal Topology

namespace K2b

section
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]
  (A B M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)

/-- recovered offspring vector. -/
noncomputable def kof (r : Fin 2) (v : Fin 2 → ℝ) : ℕ × ℕ :=
  (⌊∑ c, M r 0 c * v c + mb ρ r 0 + (if (0 : Fin 2) = r then 1 else 0)⌋₊,
   ⌊∑ c, M r 1 c * v c + mb ρ r 1 + (if (1 : Fin 2) = r then 1 else 0)⌋₊)

lemma measurable_kof (r : Fin 2) : Measurable (kof ρ M r) := by
  unfold kof
  refine Measurable.prodMk (Nat.measurable_floor.comp ?_) (Nat.measurable_floor.comp ?_)
  all_goals exact ((Finset.measurable_sum _ fun c _ =>
    measurable_const.mul (measurable_pi_apply c)).add_const _).add_const _

noncomputable def Drec (s : ℕ → Fin 6 → ℝ) (p : Fin 2 × ℕ) : ℝ × (ℕ × ℕ) :=
  (s p.2 (e6 (p.1, 0)) + 1, kof ρ M p.1 (fun c => s p.2 (e6 (p.1, c.succ))))

lemma measurable_Drec : Measurable (Drec ρ M) := by
  refine measurable_pi_lambda _ fun p => Measurable.prodMk ?_ ?_
  · exact ((measurable_pi_apply _).comp (measurable_pi_apply _)).add_const _
  · exact (measurable_kof ρ M p.1).comp (measurable_pi_lambda _ fun c =>
      (measurable_pi_apply _).comp (measurable_pi_apply _))

def GoodSeq : Set (ℕ → Fin 6 → ℝ) :=
  {s | ∀ (i : ℕ) (r a : Fin 2), ξf r (kof ρ M r (fun c => s i (e6 (r, c.succ)))) a =
    ∑ c, M r a c * s i (e6 (r, c.succ)) + mb ρ r a}

lemma measurableSet_GoodSeq : MeasurableSet (GoodSeq ρ M) := by
  unfold GoodSeq
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun r => MeasurableSet.iInter fun a => ?_
  refine measurableSet_eq_fun ?_ ?_
  · exact (measurable_ξf r a).comp ((measurable_kof ρ M r).comp (measurable_pi_lambda _ fun c =>
      (measurable_pi_apply (e6 (r, c.succ))).comp (measurable_pi_apply i)))
  · exact (Finset.measurable_sum _ fun c _ => measurable_const.mul
      ((measurable_pi_apply (e6 (r, c.succ))).comp (measurable_pi_apply i))).add_const _

variable (hsecond : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ) ^ 2) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ) ^ 2) (ρ i))

include hsecond in
lemma ae_ident (r : Fin 2) (hD : (M r * A r - 1) * Cv ρ r * (M r * A r - 1)ᵀ = 0) :
    ∀ᵐ k ∂ρ r, ∀ a, ∑ b, (M r * A r - 1) a b * ξc ρ r k b = 0 := by
  rw [ae_all_iff]
  intro a
  set D := M r * A r - 1
  have h0 : ∫ k, (∑ b, D a b * ξc ρ r k b) * (∑ b, D a b * ξc ρ r k b) ∂ρ r = 0 := by
    rw [integral_sum_mul_sum _ _ (fun b k => ξc ρ r k b) (fun b => memLp_ξc ρ hsecond r b)]
    have := congrFun (congrFun hD a) a
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at this
    rw [← this]
    simp only [Cv, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  have hint : Integrable (fun k => (∑ b, D a b * ξc ρ r k b) * (∑ b, D a b * ξc ρ r k b))
      (ρ r) := by
    have hm : MemLp (fun k => ∑ b, D a b * ξc ρ r k b) 2 (ρ r) :=
      memLp_finsetSum _ fun b _ => (memLp_ξc ρ hsecond r b).const_mul _
    exact hm.integrable_mul hm
  have := (integral_eq_zero_iff_of_nonneg (fun k => mul_self_nonneg _) hint).1 h0
  filter_upwards [this] with k hk
  simpa using hk

omit hρ in
lemma recover_V (r : Fin 2) (hMB : M r * B r = 0) (y : Rsp)
    (hy : ∀ a, ∑ b, (M r * A r - 1) a b * ξc ρ r y.2.1 b = 0) (a : Fin 2) :
    ∑ c, M r a c * Vf ρ A B r y c = ξc ρ r y.2.1 a := by
  fin_cases a
  · have h1 := hy 0
    have h20 := congrFun (congrFun hMB 0) 0
    have h21 := congrFun (congrFun hMB 0) 1
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
      Fin.sum_univ_two] at h1 h20 h21
    simp only [Vf, Fin.sum_univ_two]
    simp at h1 h20 h21 ⊢
    linear_combination h1 + y.2.2 0 * h20 + y.2.2 1 * h21
  · have h1 := hy 1
    have h20 := congrFun (congrFun hMB 1) 0
    have h21 := congrFun (congrFun hMB 1) 1
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
      Fin.sum_univ_two] at h1 h20 h21
    simp only [Vf, Fin.sum_univ_two]
    simp at h1 h20 h21 ⊢
    linear_combination h1 + y.2.2 0 * h20 + y.2.2 1 * h21

omit hρ in
lemma kof_eq (r : Fin 2) (k : ℕ × ℕ) (v : Fin 2 → ℝ)
    (hv : ∀ a, ∑ c, M r a c * v c = ξc ρ r k a) : kof ρ M r v = k := by
  unfold kof
  rw [hv 0, hv 1]
  simp only [ξc, ξf]
  ext
  · simp only [if_true, sub_add_cancel]
    exact Nat.floor_natCast _
  · simp only [one_ne_zero, if_false, sub_add_cancel]
    exact Nat.floor_natCast _

omit hρ in
lemma Yst_succ (i : ℕ) (ω : ℕ → Fin 2 → Rsp) (r c : Fin 2) :
    Yst ρ A B i ω (e6 (r, c.succ)) = Vf ρ A B r (ω i r) c := by
  simp only [Yst, Fst, Equiv.symm_apply_apply]; rfl

omit hρ in
lemma Yst_zero (i : ℕ) (ω : ℕ → Fin 2 → Rsp) (r : Fin 2) :
    Yst ρ A B i ω (e6 (r, 0)) = (ω i r).1 - 1 := by
  simp only [Yst, Fst, Equiv.symm_apply_apply]; rfl

include hsecond in
lemma steps_good (hMB : ∀ r, M r * B r = 0)
    (hD : ∀ r, (M r * A r - 1) * Cv ρ r * (M r * A r - 1)ᵀ = 0) :
    ∀ᵐ ω ∂P0 ρ, (fun i => Yst ρ A B i ω) ∈ GoodSeq ρ M ∧
      Drec ρ M (fun i => Yst ρ A B i ω) = drv ω := by
  have hall : ∀ᵐ ω ∂P0 ρ, ∀ (i : ℕ) (r : Fin 2) (a : Fin 2),
      ∑ b, (M r * A r - 1) a b * ξc ρ r (ω i r).2.1 b = 0 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro r
    have mp1 : MeasurePreserving (fun y : Rsp => y.2.1) (μr ρ r) (ρ r) := by
      unfold μr
      exact measurePreserving_fst.comp measurePreserving_snd
    have mp : MeasurePreserving (fun ω : ℕ → Fin 2 → Rsp => (ω i r).2.1) (P0 ρ) (ρ r) :=
      mp1.comp ((measurePreserving_eval_infinitePi (fun r : Fin 2 => μr ρ r) r).comp
        (mp_eval_P0 ρ i))
    exact mp.quasiMeasurePreserving.ae (ae_ident ρ A M hsecond r (hD r))
  filter_upwards [hall] with ω hω
  have hv : ∀ (i : ℕ) (r a : Fin 2),
      ∑ c, M r a c * Yst ρ A B i ω (e6 (r, c.succ)) = ξc ρ r (ω i r).2.1 a := by
    intro i r a
    simp_rw [Yst_succ]
    exact recover_V ρ A B M r (hMB r) (ω i r) (hω i r) a
  have hk : ∀ (i : ℕ) (r : Fin 2),
      kof ρ M r (fun c => Yst ρ A B i ω (e6 (r, c.succ))) = (ω i r).2.1 :=
    fun i r => kof_eq ρ M r _ _ (hv i r)
  refine ⟨fun i r a => ?_, ?_⟩
  · rw [hk i r, hv i r a]; simp [ξc]
  · funext p
    simp only [Drec, drv, hk p.2 p.1, Yst_zero, sub_add_cancel]

end

end K2b

end


set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators

open EthierKurtz

theorem solution
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hsecond : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)^2) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)^2) (ρ i)) :
    let ξ := fun (r : Fin 2) (k : ℕ × ℕ) (a : Fin 2) =>
      (if a = 0 then (k.1 : ℝ) else (k.2 : ℝ)) - (if a = r then 1 else 0)
    let mbar := fun (r a : Fin 2) => ∫ k, ξ r k a ∂ρ r
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (D : ℕ → Ω → (Fin 2 × ℕ → ℝ × (ℕ × ℕ)))
      (B : Fin 2 → Fin 3 → ℝ≥0 → Ω → ℝ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure P ∧
      (∀ n, Measurable (D n)) ∧
      (∀ n, Measure.map (D n) P =
        Measure.infinitePi (fun p : Fin 2 × ℕ => (expMeasure 1).prod (ρ p.1))) ∧
      (∀ r c, IsBrownianReal (B r c) P) ∧
      (∀ r c t, Measurable (B r c t)) ∧
      (∀ r c w, Continuous (fun t => B r c t w)) ∧
      iIndepFun (fun (rc : Fin 2 × Fin 3) w (t : ℝ≥0) => B rc.1 rc.2 t w) P ∧
      (∀ r a b, ∑ c, M r a c * M r b c =
        ∫ k, ξ r k a * ξ r k b ∂ρ r - mbar r a * mbar r b) ∧
      (∀ᵐ w ∂P, ∀ U : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : ℝ≥0, u ≤ U →
        ∀ r : Fin 2,
          |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊, (D n w (r, i)).1 -
              ((n + 1 : ℕ) : ℝ) ^ 2 * u) / (n + 1 : ℕ) - B r 0 u w| < ε ∧
          ∀ a : Fin 2,
            |(∑ i ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) ^ 2 * u⌋₊, ξ r (D n w (r, i)).2 a -
                ((n + 1 : ℕ) : ℝ) ^ 2 * u * mbar r a) / (n + 1 : ℕ) -
              ∑ c : Fin 2, M r a c * B r c.succ u w| < ε) := by
  intro ξ mbar
  classical
  choose M A B hMM hAB hMB hD using fun r => K2b.Cv_whit ρ hsecond r
  have hYs := K2b.isStd_Yst ρ A B hsecond hAB
  obtain ⟨Ωf, mΩf, Q, S, Wf, hQ, hSm, hSlaw, hWB, hWm, hWc, hWind, hconv⟩ := hYs.strong
  have hgood := K2b.steps_good ρ A B M hsecond hMB hD
  have hstepsm : Measurable (fun ω (k : ℕ) => K2b.Yst ρ A B k ω) :=
    measurable_pi_lambda _ fun k => (K2b.measurable_Fst ρ A B).comp (measurable_pi_apply k)
  have hDm := K2b.measurable_Drec ρ M
  refine ⟨Ωf, mΩf, Q, fun n ω => K2b.Drec ρ M (S n ω), fun r c t ω => Wf (K2b.e6 (r, c)) t ω,
    M, hQ, fun n => hDm.comp (hSm n), ?_, fun r c => hWB _, fun r c t => hWm _ t,
    fun r c ω => hWc _ ω, ?_, ?_, ?_⟩
  · intro n
    show Measure.map (K2b.Drec ρ M ∘ S n) Q = _
    rw [← Measure.map_map hDm (hSm n), hSlaw n, Measure.map_map hDm hstepsm]
    have hae : (K2b.Drec ρ M ∘ fun ω k => K2b.Yst ρ A B k ω) =ᵐ[K2b.P0 ρ] K2b.drv :=
      hgood.mono fun ω h => h.2
    rw [Measure.map_congr hae]
    exact K2b.drv_law ρ
  · exact hWind.precomp K2b.e6.injective
  · intro r a b
    have h := congrFun (congrFun (hMM r) a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [h, K2b.Cv_eq ρ hsecond]
    rfl
  · have hGQ : ∀ n, ∀ᵐ ω ∂Q, S n ω ∈ K2b.GoodSeq ρ M := by
      intro n
      have h1 : (Q.map (S n)) (K2b.GoodSeq ρ M)ᶜ = 0 := by
        rw [hSlaw n, Measure.map_apply hstepsm (K2b.measurableSet_GoodSeq ρ M).compl]
        exact measure_mono_null (fun ω hω => hω) (ae_iff.1 (hgood.mono fun ω h => h.1))
      rw [Measure.map_apply (hSm n) (K2b.measurableSet_GoodSeq ρ M).compl] at h1
      exact ae_iff.2 h1
    filter_upwards [hconv, ae_all_iff.2 hGQ] with ω hc hG
    intro U ε hε
    set Mabs : ℝ := ∑ r, ∑ a, ∑ c, |M r a c| with hMabs
    set mabs : ℝ := ∑ r, ∑ a, |K2b.mb ρ r a| with hmabs
    have hMabs0 : 0 ≤ Mabs := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hmabs0 : 0 ≤ mabs := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _
    set ε' : ℝ := ε / (2 * (Mabs + 1)) with hε'
    have hε'0 : 0 < ε' := by positivity
    have hε'2 : ε' ≤ ε / 2 := by
      rw [hε', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hMε : Mabs * ε' < ε / 2 := by
      rw [hε', mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hN : ∀ᶠ n in atTop, (1 + mabs) / K2b.NN n < ε / 2 := by
      have : Tendsto (fun n => (1 + mabs) / K2b.NN n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop K2b.tendsto_NN
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hc U ε' hε'0, hN] with n hn hn2 u hu r
    have hNpos := K2b.NN_pos n
    have hN1 := K2b.NN_ge_one n
    simp only [K2b.NN] at hn hn2 hNpos hN1
    set N : ℝ := ((n + 1 : ℕ) : ℝ) with hNdef
    set m := ⌊N ^ 2 * u⌋₊ with hmdef
    have hm0 : (m : ℝ) ≤ N ^ 2 * u := Nat.floor_le (by positivity)
    have hm1 : N ^ 2 * u < m + 1 := Nat.lt_floor_add_one _
    have hinvN : 1 / N ≤ (1 + mabs) / N := by
      apply div_le_div_of_nonneg_right (by linarith) hNpos.le
    have hmN : |((m : ℝ) - N ^ 2 * u) / N| ≤ 1 / N := by
      rw [abs_div, abs_of_pos hNpos]
      apply div_le_div_of_nonneg_right _ hNpos.le
      rw [abs_le]; constructor <;> linarith
    constructor
    · have hsum : ∑ i ∈ Finset.range m, (K2b.Drec ρ M (S n ω) (r, i)).1 =
          (∑ i ∈ Finset.range m, S n ω i (K2b.e6 (r, 0))) + m := by
        simp only [K2b.Drec, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
      rw [hsum]
      have h1 := hn u hu (K2b.e6 (r, 0))
      have e : ((∑ i ∈ Finset.range m, S n ω i (K2b.e6 (r, 0))) + m - N ^ 2 * u) / N -
          Wf (K2b.e6 (r, 0)) u ω =
          ((∑ i ∈ Finset.range m, S n ω i (K2b.e6 (r, 0))) / N - Wf (K2b.e6 (r, 0)) u ω) +
            ((m : ℝ) - N ^ 2 * u) / N := by ring
      rw [e]
      calc _ ≤ |(∑ i ∈ Finset.range m, S n ω i (K2b.e6 (r, 0))) / N - Wf (K2b.e6 (r, 0)) u ω|
            + |((m : ℝ) - N ^ 2 * u) / N| := abs_add_le _ _
        _ < ε' + 1 / N := add_lt_add_of_lt_of_le h1 hmN
        _ ≤ ε := by linarith
    · intro a
      have hGi : ∀ i, ξ r (K2b.Drec ρ M (S n ω) (r, i)).2 a =
          M r a 0 * S n ω i (K2b.e6 (r, 1)) + M r a 1 * S n ω i (K2b.e6 (r, 2)) +
            K2b.mb ρ r a := by
        intro i
        have := hG n i r a
        simp only [Fin.sum_univ_two] at this
        exact this
      have hsum : ∑ i ∈ Finset.range m, ξ r (K2b.Drec ρ M (S n ω) (r, i)).2 a =
          M r a 0 * (∑ i ∈ Finset.range m, S n ω i (K2b.e6 (r, 1))) +
          M r a 1 * (∑ i ∈ Finset.range m, S n ω i (K2b.e6 (r, 2))) + m * K2b.mb ρ r a := by
        simp only [hGi, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      have hmb : mbar r a = K2b.mb ρ r a := rfl
      rw [hsum, hmb, Fin.sum_univ_two]
      have h1 := hn u hu (K2b.e6 (r, 1))
      have h2 := hn u hu (K2b.e6 (r, 2))
      set d1 := (∑ i ∈ Finset.range m, S n ω i (K2b.e6 (r, 1))) / N - Wf (K2b.e6 (r, 1)) u ω
      set d2 := (∑ i ∈ Finset.range m, S n ω i (K2b.e6 (r, 2))) / N - Wf (K2b.e6 (r, 2)) u ω
      have e : (M r a 0 * (∑ i ∈ Finset.range m, S n ω i (K2b.e6 (r, 1))) +
          M r a 1 * (∑ i ∈ Finset.range m, S n ω i (K2b.e6 (r, 2))) + m * K2b.mb ρ r a -
            N ^ 2 * u * K2b.mb ρ r a) / N -
          (M r a 0 * Wf (K2b.e6 (r, (0 : Fin 2).succ)) u ω +
            M r a 1 * Wf (K2b.e6 (r, (1 : Fin 2).succ)) u ω) =
          M r a 0 * d1 + M r a 1 * d2 + ((m : ℝ) - N ^ 2 * u) / N * K2b.mb ρ r a := by
        simp only [d1, d2]
        have : (0 : Fin 2).succ = (1 : Fin 3) := rfl
        have : (1 : Fin 2).succ = (2 : Fin 3) := rfl
        simp only [*]
        field_simp
        ring
      rw [e]
      have hMa : |M r a 0| + |M r a 1| ≤ Mabs := by
        have h3 : ∑ c, |M r a c| ≤ ∑ a, ∑ c, |M r a c| :=
          Finset.single_le_sum (f := fun a => ∑ c, |M r a c|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
        have h4 : ∑ a, ∑ c, |M r a c| ≤ Mabs :=
          Finset.single_le_sum (f := fun r => ∑ a, ∑ c, |M r a c|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ r)
        rw [Fin.sum_univ_two] at h3
        linarith
      have hmb' : |K2b.mb ρ r a| ≤ mabs := by
        have h3 : |K2b.mb ρ r a| ≤ ∑ a, |K2b.mb ρ r a| :=
          Finset.single_le_sum (f := fun a => |K2b.mb ρ r a|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ a)
        have h4 : ∑ a, |K2b.mb ρ r a| ≤ mabs :=
          Finset.single_le_sum (f := fun r => ∑ a, |K2b.mb ρ r a|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
        linarith
      have hd1 := h1.le
      have hd2 := h2.le
      calc |M r a 0 * d1 + M r a 1 * d2 + ((m : ℝ) - N ^ 2 * u) / N * K2b.mb ρ r a|
          ≤ |M r a 0| * |d1| + |M r a 1| * |d2| + 1 / N * |K2b.mb ρ r a| := by
            refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
              (le_of_eq (by rw [abs_mul, abs_mul]))) ?_)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hmN (abs_nonneg _)
        _ ≤ |M r a 0| * ε' + |M r a 1| * ε' + 1 / N * mabs := by
            gcongr
        _ ≤ Mabs * ε' + 1 / N * mabs := by nlinarith
        _ < ε := by
            have : 1 / N * mabs ≤ (1 + mabs) / N := by
              rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
            linarith
