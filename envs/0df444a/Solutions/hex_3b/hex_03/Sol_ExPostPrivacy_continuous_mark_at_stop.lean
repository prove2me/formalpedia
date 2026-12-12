-- Prove2me | solution 1 for ExPostPrivacy.continuous_mark_at_stop
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:20:42.36677+00:00
-- url     : https://prove2.me/submissions/eb4183d2-252b-4578-a8c5-d1ad23b43ee0

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges
open MeasureTheory ProbabilityTheory Filter Topology ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section

variable {Ω I : Type} [MeasurableSpace Ω] {d k : ℕ}
    {μ : Measure Ω} {X : ℝ≥0 → Ω → Vec d} {τ : Ω → ℝ≥0}

private def ix (m : ℕ) (x : ℝ≥0) := ⌈(x:ℝ)/(1-x)*(m+1)⌉₊
private def level (m j : ℕ) : ℝ≥0 := (j:ℝ≥0)/(j + (m+1:ℝ≥0))
private def approx (m : ℕ) (x : ℝ≥0) := level m (ix m x)

private theorem ix_meas (m : ℕ) : Measurable (ix m) := by
  unfold ix
  apply Measurable.nat_ceil
  fun_prop

private theorem approx_meas (m : ℕ) : Measurable (approx m) :=
  (measurable_of_countable (level m)).comp (ix_meas m)

private theorem level_lt (m j : ℕ) : level m j < 1 := by
  unfold level
  rw [div_lt_one (by positivity)]
  exact lt_add_of_pos_right _ (by positivity)

private theorem level_iff (m j : ℕ) (x : ℝ≥0) :
    x < 1 ∧ ix m x ≤ j ↔ x ≤ level m j := by
  by_cases hx : x < 1
  · have hx' : (x:ℝ) < 1 := hx
    have h := sub_pos.mpr hx'
    rw [and_iff_right hx, ix, Nat.ceil_le, div_mul_eq_mul_div, div_le_iff₀ h,
      ← NNReal.coe_le_coe, level, NNReal.coe_div, NNReal.coe_add, NNReal.coe_add,
      NNReal.coe_one, NNReal.coe_natCast, NNReal.coe_natCast, le_div_iff₀ (by positivity)]
    constructor <;> intro hi <;> nlinarith
  · simp only [hx,false_and,false_iff]
    exact not_le.mpr ((level_lt m j).trans_le (not_lt.mp hx))

private theorem level_mono (m : ℕ) : Monotone (level m) := by
  intro j l hj
  have h := (level_iff m j (level m j)).mpr le_rfl
  exact (level_iff m l _).mp ⟨h.1,h.2.trans hj⟩

private theorem approx_lim {x : ℝ≥0} (hx : x < 1) : Tendsto (fun m => approx m x) atTop (𝓝 x) := by
  have hx' : (x:ℝ) < 1 := hx
  have h := sub_pos.mpr hx'
  let z := (x:ℝ)/(1-x)
  have hz : 0 ≤ z := by unfold z; positivity
  have hg : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun m => (ix m x:ℝ)/((m:ℝ)+1)) atTop (𝓝 z) :=
    (tendsto_nat_ceil_mul_div_atTop hz).comp hg
  have he : z/(z+1) = (x:ℝ) := by unfold z; field_simp; ring
  have hl := ht.div (ht.add (tendsto_const_nhds (x := (1:ℝ)))) (by positivity)
  rw [he] at hl
  apply NNReal.tendsto_coe.mp
  refine hl.congr' (Eventually.of_forall ?_)
  intro m
  simp only [Pi.div_apply,approx,level,NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
  field_simp

omit [MeasurableSpace Ω] in
private theorem field_mono {s t : ℝ≥0} (h : s ≤ t) : bridgeField X s ≤ bridgeField X t := by
  let f := fun (x : Set.Iic t → Vec d) (u : Set.Iic s) => x ⟨u.val, u.property.trans h⟩
  let : MeasurableSpace Ω := bridgeField X t
  have hm : Measurable (fun w (u : Set.Iic t) => X u.val w) := Measurable.of_comap_le le_rfl
  exact ((show Measurable f by unfold f; fun_prop).comp hm).comap_le

private def cell (E : Set Ω) (τ : Ω → ℝ≥0) (m j : ℕ) := (E ∩ {w | τ w < 1}) ∩ {w | ix m (τ w) = j}

private theorem cell_adapted {E : Set Ω} (hE : stoppedEvent X τ E) (m j : ℕ) :
    MeasurableSet[bridgeField X (level m j)] (cell E τ m j) := by
  have hh (l : ℕ) : (E ∩ {w | τ w < 1}) ∩ {w | ix m (τ w) ≤ l} = E ∩ {w | τ w ≤ level m l} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc, level_iff]
  cases j with
  | zero =>
    simpa only [cell, ← hh 0, Nat.le_zero] using hE.2 (level m 0) (level_lt _ _).le
  | succ j =>
    have he : cell E τ m (j+1) = (E ∩ {w | τ w ≤ level m (j+1)}) \ (E ∩ {w | τ w ≤ level m j}) := by
      rw [← hh, ← hh]
      ext w
      simp only [cell, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      grind
    rw [he]
    exact (hE.2 _ (level_lt _ _).le).diff
      (field_mono (level_mono m (Nat.le_succ j)) _ (hE.2 _ (level_lt _ _).le))

private theorem split_measure (μ : Measure Ω) {E : Set Ω} (hE : MeasurableSet E)
    (ht : Measurable τ) (hlt : ∀ᵐ w ∂μ, τ w < 1) (m : ℕ) :
    μ E = ∑' j, μ (cell E τ m j) := by
  have hm (j : ℕ) : MeasurableSet (cell E τ m j) :=
    (hE.inter (ht measurableSet_Iio)).inter (((ix_meas m).comp ht) (measurableSet_singleton j))
  have hd : Pairwise (Function.onFun Disjoint (cell E τ m)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun w hi hj => hij (hi.2.symm.trans hj.2))
  rw [← measure_iUnion hd hm]
  apply measure_congr
  filter_upwards [hlt] with w hw
  exact propext ⟨fun h => Set.mem_iUnion.mpr ⟨ix m (τ w),⟨h,hw⟩,rfl⟩, fun h =>
    (Set.mem_iUnion.mp h).choose_spec.1.1⟩

private theorem rounded_map {R : ℝ≥0 → Ω → I → Vec k} {ν : Measure (I → Vec k)}
    (hm : Measurable (Function.uncurry R))
    (hi : ∀ t : ℝ≥0, t < 1 → ∀ E : Set Ω, MeasurableSet E →
      MeasurableSet[bridgeField X t] E → ∀ S : Set (I → Vec k), MeasurableSet S →
      μ (E ∩ (R t ⁻¹' S)) = μ E * ν S)
    (ht : bridgeStop X τ) (hlt : ∀ᵐ w ∂μ, τ w < 1)
    {E : Set Ω} (he : stoppedEvent X τ E) (m : ℕ) :
    (μ.restrict E).map (fun w => R (approx m (τ w)) w) = μ E • ν := by
  have hR : Measurable (fun w => R (approx m (τ w)) w) :=
    hm.comp (((approx_meas m).comp ht.1).prodMk measurable_id)
  ext S hs
  rw [Measure.map_apply hR hs, Measure.restrict_apply (hR hs), Set.inter_comm,
    Measure.smul_apply, smul_eq_mul, split_measure μ (he.1.inter (hR hs)) ht.1 hlt m,
    split_measure μ he.1 ht.1 hlt m, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro j
  have hmj : MeasurableSet (cell E τ m j) :=
    (he.1.inter (ht.1 measurableSet_Iio)).inter (((ix_meas m).comp ht.1) (measurableSet_singleton j))
  rw [← hi (level m j) (level_lt m j) _ hmj (cell_adapted he m j) S hs]
  apply congrArg (fun s => μ s)
  ext w
  by_cases hj : ix m (τ w) = j
  · simp only [cell, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, approx, hj]
    tauto
  · simp [cell,hj]

private theorem limit_law {F : ℕ → Ω → I → Vec k} {f : Ω → I → Vec k} [IsFiniteMeasure μ]
    {ν : Measure (I → Vec k)} [IsFiniteMeasure ν] (hf : Measurable f)
    (hm : ∀ n, Measurable (F n)) (hl : ∀ᵐ w ∂μ, Tendsto (fun n => F n w) atTop (𝓝 (f w)))
    (he : ∀ n, μ.map (F n) = ν) : μ.map f = ν := by
  let P := fun J : Finset I => ν.map J.restrict
  symm
  apply IsProjectiveLimit.unique (P := P) (fun _ => rfl)
  intro J
  unfold P
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  let φ := g ∘ (J.restrict (π := fun _ => Vec k))
  have hφ : Measurable φ := g.continuous.measurable.comp J.measurable_restrict
  have htc : Continuous φ := g.continuous.comp J.continuous_restrict
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => ‖g‖)
    (F := fun n w => φ (F n w)) (f := fun w => φ (f w))
    (fun n => (hφ.comp (hm n)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _)
    (hl.mono (fun w hw => (htc.tendsto _).comp hw))
  have heq (n : ℕ) : (∫ w, φ (F n w) ∂μ) = ∫ z, φ z ∂ν := by
    rw [← integral_map (hm n).aemeasurable hφ.aestronglyMeasurable, he n]
  simp_rw [heq] at hlim
  rw [integral_map J.measurable_restrict.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map J.measurable_restrict.aemeasurable g.continuous.aestronglyMeasurable]
  change (∫ y, φ y ∂(μ.map f)) = ∫ z, φ z ∂ν
  rw [integral_map hf.aemeasurable hφ.aestronglyMeasurable]
  exact tendsto_nhds_unique hlim tendsto_const_nhds
theorem solution {d k : ℕ} {Ω I : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (hp : IsProbabilityMeasure μ) (X : ℝ≥0 → Ω → Vec d)
    (R : ℝ≥0 → Ω → I → Vec k) (ν : Measure (I → Vec k))
    (hm : Measurable (Function.uncurry R))
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t => R t w) (Set.Iio 1))
    (hi : ∀ t : ℝ≥0, t < 1 → ∀ E : Set Ω, MeasurableSet E →
      MeasurableSet[bridgeField X t] E → ∀ S : Set (I → Vec k), MeasurableSet S →
      μ (E ∩ (R t ⁻¹' S)) = μ E * ν S)
    (τ : Ω → ℝ≥0) (ht : bridgeStop X τ) (hlt : ∀ᵐ w ∂μ, τ w < 1) :
    ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set (I → Vec k), MeasurableSet S →
      μ (E ∩ ((fun w => R (τ w) w) ⁻¹' S)) = μ E * ν S := by
  have : IsProbabilityMeasure ν := by
    have h := hi 0 zero_lt_one Set.univ MeasurableSet.univ MeasurableSet.univ Set.univ MeasurableSet.univ
    exact ⟨by simpa using h.symm⟩
  intro E he S hs
  have hr : Measurable (fun w => R (τ w) w) := hm.comp (ht.1.prodMk measurable_id)
  have : IsFiniteMeasure (μ E • ν) := ⟨by simp [Measure.smul_apply]⟩
  have heq : (μ.restrict E).map (fun w => R (τ w) w) = μ E • ν := by
    refine limit_law hr (fun m => hm.comp (((approx_meas m).comp ht.1).prodMk measurable_id))
      ?_ (rounded_map hm hi ht hlt he)
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_of_ae hlt] with w hw hw'
    exact (hw.continuousAt (Iio_mem_nhds hw')).tendsto.comp (approx_lim hw')
  rw [Set.inter_comm, ← Measure.restrict_apply (hr hs), ← Measure.map_apply hr hs, heq,
    Measure.smul_apply, smul_eq_mul]
