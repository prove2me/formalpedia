-- Prove2me | solution 1 for SepMeasures.Supplement.theorem_1_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:39:47.414339+00:00
-- url     : https://prove2.me/submissions/f8d93521-a422-4ef5-9be6-ae3408fdaa7a

import Mathlib
import Definitions.hex_8d.hex_f5.Def_SepMeasures_CutValue
import Definitions.hex_0a.hex_75.Def_SepMeasures_Families
import Theorems.hex_05.hex_c8.Thm_SepMeasures_lemma_2_4

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.Common

variable {d : ℕ}

theorem seminorm_continuous (N : Seminorm ℝ (E d)) : Continuous N := by
  have h : ConvexOn ℝ Set.univ N := N.convexOn
  exact continuousOn_univ.mp (h.continuousOn isOpen_univ)

theorem volume_inner_eq (u : E d) (hu : u ≠ 0) (c : ℝ) :
    volume {x : E d | inner ℝ u x = c} = 0 := by
  set a : E d := (c / ‖u‖ ^ 2) • u with ha
  have hau : inner ℝ u a = c := by
    rw [ha, inner_smul_right, real_inner_self_eq_norm_sq]
    have : ‖u‖ ^ 2 ≠ 0 := by
      have := norm_pos_iff.mpr hu; positivity
    field_simp
  set S : Submodule ℝ (E d) := LinearMap.ker (innerSL ℝ u : E d →ₗ[ℝ] ℝ) with hS
  have hS' : S ≠ ⊤ := by
    intro h
    have : u ∈ S := h ▸ Submodule.mem_top
    rw [hS, LinearMap.mem_ker] at this
    have h2 : inner ℝ u u = (0:ℝ) := this
    exact hu (inner_self_eq_zero.mp h2)
  have h0 := Measure.addHaar_submodule (volume : Measure (E d)) S hS'
  have : {x : E d | inner ℝ u x = c} = (fun x => x + (-a)) ⁻¹' (S : Set (E d)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, hS, LinearMap.mem_ker]
    change _ ↔ inner ℝ u (x + -a) = (0:ℝ)
    rw [inner_add_right, inner_neg_right, hau]
    constructor <;> intro h <;> linarith
  rw [this, measure_preimage_add_right]
  exact h0

theorem volume_hyp (H : Hyp d) : volume H.set = 0 := volume_inner_eq H.u H.hu H.c

theorem measurableSet_pos (H : Hyp d) : MeasurableSet H.pos :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

theorem measurableSet_neg (H : Hyp d) : MeasurableSet H.neg :=
  (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet

theorem sign_eq_indicator (H : Hyp d) :
    H.sign = fun x => H.pos.indicator (fun _ => (1:ℝ)) x - H.neg.indicator (fun _ => (1:ℝ)) x := by
  funext x
  unfold Hyp.sign
  by_cases h1 : H.c < inner ℝ H.u x
  · have h2 : ¬ inner ℝ H.u x < H.c := by linarith
    simp [Hyp.pos, Hyp.neg, Set.indicator, h1, h2]
  · by_cases h2 : inner ℝ H.u x < H.c
    · simp [Hyp.pos, Hyp.neg, Set.indicator, h1, h2]
    · simp [Hyp.pos, Hyp.neg, Set.indicator, h1, h2]

theorem measurable_sign (H : Hyp d) : Measurable H.sign := by
  rw [sign_eq_indicator]
  exact (measurable_const.indicator (measurableSet_pos H)).sub
    (measurable_const.indicator (measurableSet_neg H))

theorem abs_sign_le (H : Hyp d) (x : E d) : |H.sign x| ≤ 1 := by
  unfold Hyp.sign; split_ifs <;> simp

theorem integrable_sign (μ : Measure (E d)) [IsFiniteMeasure μ] (H : Hyp d) :
    Integrable H.sign μ :=
  Integrable.of_bound (measurable_sign H).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa using abs_sign_le H x)

theorem integrable_norm (N : Seminorm ℝ (E d)) {μ : Measure (E d)}
    (h : FiniteFirstMoment N μ) : Integrable (fun x => N x) μ := by
  refine ⟨(seminorm_continuous N).aestronglyMeasurable, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal ?_).mpr h
  exact Filter.Eventually.of_forall fun x => apply_nonneg N x

theorem integrable_dist (N : Seminorm ℝ (E d)) {μ ν : Measure (E d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : FiniteFirstMoment N μ) (hν : FiniteFirstMoment N ν) :
    Integrable (fun p : E d × E d => N (p.1 - p.2)) (μ.prod ν) := by
  have h1 : Integrable (fun p : E d × E d => N p.1) (μ.prod ν) :=
    (integrable_norm N hμ).comp_fst ν
  have h2 : Integrable (fun p : E d × E d => N p.2) (μ.prod ν) :=
    (integrable_norm N hν).comp_snd μ
  refine (h1.add h2).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact ((seminorm_continuous N).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (apply_nonneg N _)]
    exact map_sub_le_add N p.1 p.2

theorem cutVal_nonneg (N : Seminorm ℝ (E d)) (μ ν : Measure (E d)) (H : Hyp d) :
    0 ≤ cutVal N μ ν H := by
  unfold cutVal
  exact integral_nonneg fun p => apply_nonneg N _

theorem totalDist_nonneg (N : Seminorm ℝ (E d)) (μ ν : Measure (E d)) :
    0 ≤ totalDist N μ ν :=
  integral_nonneg fun p => apply_nonneg N _

theorem hyp_nonempty (hd : 1 ≤ d) : Nonempty (Hyp d) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
  intro h
  have := congrArg (fun v : E d => v ⟨0, by omega⟩) h
  simp at this

theorem atoms_eq_empty_of_ac (hd : 1 ≤ d) {μ : Measure (E d)} (h : μ ≪ volume) : atoms μ = ∅ := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  ext x
  simp only [atoms, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
  exact h (measure_singleton x)

theorem nonatomic_of_ac (hd : 1 ≤ d) {μ : Measure (E d)} (h : μ ≪ volume) : nonatomic μ = μ := by
  unfold nonatomic
  rw [atoms_eq_empty_of_ac hd h]
  simp

/-- Two absolutely continuous probability measures with finite first moments and bounded support
form a pair of `Pbc`. -/
theorem mem_Pbc_of (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) {μ ν : Measure (E d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : FiniteFirstMoment N μ) (hν : FiniteFirstMoment N ν)
    (hμac : μ ≪ volume) (hνac : ν ≪ volume)
    (hb : ∃ R : ℝ, μ (Metric.closedBall 0 R)ᶜ = 0 ∧ ν (Metric.closedBall 0 R)ᶜ = 0) :
    (μ, ν) ∈ Pbc d N := by
  refine ⟨⟨⟨⟨inferInstance, inferInstance, hμ, hν⟩, ?_, ?_, ?_⟩, hb⟩, hμac, hνac⟩
  · change Disjoint (atoms μ) (atoms ν)
    rw [atoms_eq_empty_of_ac hd hμac]; exact Set.empty_disjoint _
  · change AffGenPos d (atoms μ ∪ atoms ν)
    rw [atoms_eq_empty_of_ac hd hμac, atoms_eq_empty_of_ac hd hνac, Set.union_empty]
    intro t ht _
    have : t = ∅ := by
      rw [← Finset.coe_eq_empty]
      exact Set.subset_empty_iff.mp ht
    subst this
    haveI : IsEmpty ((∅ : Finset (E d)) : Set (E d)) := by simp
    exact affineIndependent_of_subsingleton ℝ _
  · intro H
    change nonatomic μ H.set = 0 ∧ nonatomic ν H.set = 0
    rw [nonatomic_of_ac hd hμac, nonatomic_of_ac hd hνac]
    exact ⟨hμac (volume_hyp H), hνac (volume_hyp H)⟩

theorem finiteFirstMoment_of_bounded (N : Seminorm ℝ (E d)) {μ : Measure (E d)}
    [IsFiniteMeasure μ] {R : ℝ} (h : μ (Metric.closedBall 0 R)ᶜ = 0) : FiniteFirstMoment N μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E d) R).exists_bound_of_continuousOn
    (seminorm_continuous N).continuousOn
  unfold FiniteFirstMoment
  have hae : ∀ᵐ x ∂μ, ENNReal.ofReal (N x) ≤ ENNReal.ofReal C := by
    have : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : E d) R := ae_iff.mpr h
    filter_upwards [this] with x hx
    exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (hC x hx))
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end SepMeasures.Dev.Common
end

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.S14

open SepMeasures.Dev.Common

variable {d : ℕ}

/-- Uniform measure on the Euclidean ball of radius `r` around `z`. -/
noncomputable def U (r : ℝ) (z : E d) : Measure (E d) :=
  ProbabilityTheory.cond volume (Metric.closedBall z r)

theorem U_prob {r : ℝ} (hr : 0 < r) (z : E d) : IsProbabilityMeasure (U r z) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (Metric.measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne

theorem U_ac (r : ℝ) (z : E d) : U r z ≪ volume := ProbabilityTheory.cond_absolutelyContinuous

theorem U_support (r : ℝ) (z : E d) : U r z (Metric.closedBall z r)ᶜ = 0 := by
  unfold U
  rw [ProbabilityTheory.cond_apply measurableSet_closedBall]
  simp

/-- The point reflection `x ↦ s - x` exchanges the uniform balls around `z` and `s - z`. -/
theorem U_map (r : ℝ) (s z : E d) : (U r z).map (fun x => s - x) = U r (s - z) := by
  have hmp : MeasurePreserving (fun x : E d => s - x) volume volume :=
    Measure.measurePreserving_sub_left volume s
  have hm : Measurable (fun x : E d => s - x) := measurable_const.sub measurable_id
  have hpre : ∀ w : E d, (fun x => s - x) ⁻¹' Metric.closedBall (s - w) r = Metric.closedBall w r := by
    intro w
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall]
    rw [dist_sub_left]
  ext A hA
  rw [Measure.map_apply hm hA]
  unfold U
  rw [ProbabilityTheory.cond_apply measurableSet_closedBall,
    ProbabilityTheory.cond_apply measurableSet_closedBall]
  have h1 : volume (Metric.closedBall (s - z) r) = volume (Metric.closedBall z r) := by
    rw [← hpre z]
    exact (hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet).symm
  have h2 : volume (Metric.closedBall z r ∩ (fun x => s - x) ⁻¹' A)
      = volume (Metric.closedBall (s - z) r ∩ A) := by
    rw [← hpre z, ← Set.preimage_inter]
    exact hmp.measure_preimage (measurableSet_closedBall.inter hA).nullMeasurableSet
  rw [h1, h2]

noncomputable def mix (r : ℝ) (a b : E d) : Measure (E d) :=
  (2 : ENNReal)⁻¹ • U r a + (2 : ENNReal)⁻¹ • U r b

theorem mix_prob {r : ℝ} (hr : 0 < r) (a b : E d) : IsProbabilityMeasure (mix r a b) := by
  have := U_prob hr a
  have := U_prob hr b
  refine ⟨?_⟩
  simp only [mix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

theorem mix_ac (r : ℝ) (a b : E d) : mix r a b ≪ volume :=
  Measure.AbsolutelyContinuous.add_left ((U_ac r a).smul_left _) ((U_ac r b).smul_left _)

theorem mix_support (r : ℝ) (a b : E d) :
    mix r a b (Metric.closedBall a r ∪ Metric.closedBall b r)ᶜ = 0 := by
  have h1 : U r a (Metric.closedBall a r ∪ Metric.closedBall b r)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) (U_support r a)
  have h2 : U r b (Metric.closedBall a r ∪ Metric.closedBall b r)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right) (U_support r b)
  simp only [mix, Measure.add_apply, Measure.smul_apply, h1, h2, smul_zero, add_zero]

theorem mix_map (r : ℝ) (s a b : E d) (hab : s - a = b) :
    (mix r a b).map (fun x => s - x) = mix r a b := by
  have hm : Measurable (fun x : E d => s - x) := measurable_const.sub measurable_id
  have hba : s - b = a := by rw [← hab]; abel
  unfold mix
  rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul, U_map, U_map, hab, hba,
    add_comm]

/-- A reflection-symmetric measure has sign expectations of a common sign. -/
theorem sign_symm (μ : Measure (E d)) [IsFiniteMeasure μ] (s : E d)
    (hμ : μ.map (fun x => s - x) = μ) (H : Hyp d) :
    (H.c ≤ inner ℝ H.u s / 2 → 0 ≤ ∫ x, H.sign x ∂μ) ∧
    (inner ℝ H.u s / 2 ≤ H.c → ∫ x, H.sign x ∂μ ≤ 0) := by
  have hm : Measurable (fun x : E d => s - x) := measurable_const.sub measurable_id
  have h1 : ∫ x, H.sign x ∂μ = ∫ x, H.sign (s - x) ∂μ := by
    conv_lhs => rw [← hμ]
    exact integral_map hm.aemeasurable (measurable_sign H).aestronglyMeasurable
  have hi : Integrable (fun x => H.sign (s - x)) μ :=
    Integrable.of_bound ((measurable_sign H).comp hm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simpa using abs_sign_le H (s - x))
  have h2 : 2 * ∫ x, H.sign x ∂μ = ∫ x, (H.sign x + H.sign (s - x)) ∂μ := by
    rw [integral_add (integrable_sign μ H) hi, ← h1]; ring
  constructor
  · intro hc
    have : 0 ≤ ∫ x, (H.sign x + H.sign (s - x)) ∂μ := by
      refine integral_nonneg fun x => ?_
      simp only [Hyp.sign, inner_sub_right, Pi.zero_apply]
      split_ifs <;> linarith
    linarith
  · intro hc
    have : ∫ x, (H.sign x + H.sign (s - x)) ∂μ ≤ 0 := by
      refine integral_nonpos fun x => ?_
      simp only [Hyp.sign, inner_sub_right, Pi.zero_apply]
      split_ifs <;> linarith
    linarith

theorem upper (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) (hN : ∀ x, N x = 0 → x = 0)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) :
    cutRatio N (P d N) ≤ (1 + 2 * ρ) / 2 / (1 - 2 * ρ) := by
  have hd0 : 0 < d := hd
  obtain ⟨u, hu⟩ : ∃ u : E d, N u = 1 := by
    set e : E d := EuclideanSpace.single ⟨0, hd0⟩ 1 with he
    have hene : e ≠ 0 := by
      intro h
      have := congrArg (fun v : E d => v ⟨0, hd0⟩) h
      simp [he] at this
    have hNe : 0 < N e := lt_of_le_of_ne (apply_nonneg N e) fun h => hene (hN e h.symm)
    refine ⟨(N e)⁻¹ • e, ?_⟩
    rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hNe.le, inv_mul_cancel₀ hNe.ne']
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x : E d, N x ≤ M * ‖x‖ :=
    Seminorm.bound_of_continuous_normedSpace N (seminorm_continuous N)
  set r : ℝ := ρ / M with hr
  have hr0 : 0 < r := div_pos hρ hM0
  have hMr : M * r = ρ := by rw [hr]; field_simp
  set s : E d := u + u with hs
  set μ : Measure (E d) := mix r u u with hμdef
  set ν : Measure (E d) := mix r 0 s with hνdef
  haveI : IsProbabilityMeasure μ := mix_prob hr0 _ _
  haveI : IsProbabilityMeasure ν := mix_prob hr0 _ _
  have hμac : μ ≪ volume := mix_ac _ _ _
  have hνac : ν ≪ volume := mix_ac _ _ _
  set R : ℝ := ‖u‖ + ‖s‖ + r with hR
  have hsub : ∀ z : E d, ‖z‖ ≤ ‖u‖ + ‖s‖ → Metric.closedBall z r ⊆ Metric.closedBall 0 R := by
    intro z hz
    apply Metric.closedBall_subset_closedBall'
    rw [dist_zero_right, hR]; linarith
  have hμb : μ (Metric.closedBall 0 R)ᶜ = 0 := by
    refine measure_mono_null (Set.compl_subset_compl.mpr (Set.union_subset
      (hsub u ?_) (hsub u ?_))) (mix_support r u u) <;> linarith [norm_nonneg s]
  have hνb : ν (Metric.closedBall 0 R)ᶜ = 0 := by
    refine measure_mono_null (Set.compl_subset_compl.mpr (Set.union_subset
      (hsub 0 ?_) (hsub s ?_))) (mix_support r 0 s)
    · rw [norm_zero]; positivity
    · linarith [norm_nonneg u]
  have hμm := finiteFirstMoment_of_bounded N hμb
  have hνm := finiteFirstMoment_of_bounded N hνb
  have hmem : (μ, ν) ∈ P d N := (mem_Pbc_of hd N hμm hνm hμac hνac ⟨R, hμb, hνb⟩).1.1
  have hμae : ∀ᵐ x ∂μ, N (x - u) ≤ ρ := by
    have : ∀ᵐ x ∂μ, x ∈ Metric.closedBall u r ∪ Metric.closedBall u r :=
      ae_iff.mpr (mix_support r u u)
    filter_upwards [this] with x hx
    rw [Set.union_self, Metric.mem_closedBall, dist_eq_norm] at hx
    exact (hM _).trans (hMr ▸ mul_le_mul_of_nonneg_left hx hM0.le)
  have hνae : ∀ᵐ y ∂ν, N (y - 0) ≤ ρ ∨ N (y - s) ≤ ρ := by
    have : ∀ᵐ y ∂ν, y ∈ Metric.closedBall 0 r ∪ Metric.closedBall s r :=
      ae_iff.mpr (mix_support r 0 s)
    filter_upwards [this] with y hy
    rcases hy with hy | hy
    · rw [Metric.mem_closedBall, dist_eq_norm] at hy
      exact Or.inl ((hM _).trans (hMr ▸ mul_le_mul_of_nonneg_left hy hM0.le))
    · rw [Metric.mem_closedBall, dist_eq_norm] at hy
      exact Or.inr ((hM _).trans (hMr ▸ mul_le_mul_of_nonneg_left hy hM0.le))
  have hbounds : ∀ᵐ p ∂(μ.prod ν), 1 - 2 * ρ ≤ N (p.1 - p.2) ∧ N (p.1 - p.2) ≤ 1 + 2 * ρ := by
    have h1 : ∀ᵐ p ∂(μ.prod ν), N (p.1 - u) ≤ ρ :=
      Measure.quasiMeasurePreserving_fst.ae hμae
    have h2 : ∀ᵐ p ∂(μ.prod ν), N (p.2 - 0) ≤ ρ ∨ N (p.2 - s) ≤ ρ :=
      Measure.quasiMeasurePreserving_snd.ae hνae
    filter_upwards [h1, h2] with p hx hy
    have key : ∀ z : E d, N (u - z) = 1 → N (p.2 - z) ≤ ρ →
        1 - 2 * ρ ≤ N (p.1 - p.2) ∧ N (p.1 - p.2) ≤ 1 + 2 * ρ := by
      intro z hz hy'
      have e1 : p.1 - p.2 = (u - z) + ((p.1 - u) - (p.2 - z)) := by abel
      have e2 : u - z = (p.1 - p.2) - ((p.1 - u) - (p.2 - z)) := by abel
      have h3 : N ((p.1 - u) - (p.2 - z)) ≤ 2 * ρ :=
        (map_sub_le_add N _ _).trans (by linarith)
      constructor
      · have := map_sub_le_add N (p.1 - p.2) ((p.1 - u) - (p.2 - z))
        rw [← e2, hz] at this
        linarith
      · rw [e1]
        exact (map_add_le_add N _ _).trans (by linarith)
    rcases hy with hy | hy
    · exact key 0 (by rw [sub_zero, hu]) hy
    · refine key s ?_ hy
      have : u - s = -u := by rw [hs]; abel
      rw [this, map_neg_eq_map, hu]
  have hint := integrable_dist N hμm hνm
  have hL : 1 - 2 * ρ ≤ totalDist N μ ν := by
    unfold totalDist
    have := integral_mono_ae (integrable_const (1 - 2 * ρ)) hint (hbounds.mono fun p hp => hp.1)
    simpa using this
  have hLpos : 0 < totalDist N μ ν := lt_of_lt_of_le (by linarith) hL
  have hC : ∀ H : Hyp d, cutVal N μ ν H ≤ (1 + 2 * ρ) / 2 := by
    intro H
    have h1 : cutVal N μ ν H ≤ (1 + 2 * ρ) * (μ.prod ν).real (Sep H) := by
      unfold cutVal
      have := setIntegral_mono_ae (s := Sep H) hint.integrableOn
        (integrable_const (1 + 2 * ρ)).integrableOn (hbounds.mono fun p hp => hp.2)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at this
      exact this
    have h2 : (μ.prod ν).real (Sep H) ≤ 1 / 2 := by
      rw [SepMeasures.lemma_2_4 d hd μ ν H (hμac (volume_hyp H)) (hνac (volume_hyp H))]
      have hμs := sign_symm μ s (mix_map r s u u (by rw [hs]; abel)) H
      have hνs := sign_symm ν s (mix_map r s 0 s (by rw [sub_zero])) H
      have : 0 ≤ (∫ x, H.sign x ∂μ) * (∫ y, H.sign y ∂ν) := by
        rcases le_total H.c (inner ℝ H.u s / 2) with h | h
        · exact mul_nonneg (hμs.1 h) (hνs.1 h)
        · exact mul_nonneg_of_nonpos_of_nonpos (hμs.2 h) (hνs.2 h)
      linarith
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + 2 * ρ by linarith)
    linarith
  unfold cutRatio
  haveI := hyp_nonempty hd
  refine le_trans (ciInf_le ⟨0, ?_⟩ (⟨(μ, ν), hmem, hLpos⟩ :
    {z : Measure (E d) × Measure (E d) // z ∈ P d N ∧ 0 < totalDist N z.1 z.2})) ?_
  · rintro _ ⟨q, rfl⟩
    exact Real.iSup_nonneg fun H => div_nonneg (cutVal_nonneg _ _ _ _) (totalDist_nonneg _ _ _)
  · refine ciSup_le fun H => ?_
    change cutVal N μ ν H / totalDist N μ ν ≤ _
    exact div_le_div₀ (by linarith) (hC H) (by linarith) hL

end SepMeasures.Dev.S14

namespace SepMeasures

namespace Supplement

theorem chk_theorem_1_4 (d : ℕ) (hd : 2 ≤ d) (N : Seminorm ℝ (E d)) (hN : ∀ x, N x = 0 → x = 0) :
    cutRatio N (P d N) ≤ 1 / 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ρ : ℝ := min (1 / 4) (ε / 8) with hρdef
  have hρ : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρ4 : ρ ≤ 1 / 4 := min_le_left _ _
  have hρε : ρ ≤ ε / 8 := min_le_right _ _
  refine (Dev.S14.upper (by omega) N hN ρ hρ (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := mul_nonneg hε.le (show 0 ≤ 1 / 4 - ρ by linarith)
  nlinarith

end Supplement

end SepMeasures
end

theorem solution : type_of% @SepMeasures.Supplement.chk_theorem_1_4 := @SepMeasures.Supplement.chk_theorem_1_4
