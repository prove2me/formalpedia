-- Prove2me | solution 1 for CreativeOwnership.hull_leave_one_out
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:24:02.672703+00:00
-- url     : https://prove2.me/submissions/f8da42c4-c0e0-41e9-8850-2ddbd0e5f1d4

import Mathlib
import Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process
import Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio
import Theorems.hex_49.hex_29.Thm_CreativeOwnership_lemma_1
open MeasureTheory Filter Topology ProbabilityTheory
open scoped Pointwise

namespace CreativeOwnership.HullAux
open CreativeOwnership

lemma law_singleton_zero {d : ℕ} (hd : 1 ≤ d) (μ : Measure (Creation d)) (hμ : HasPositiveDensity μ)
    (x : Creation d) : μ {x} = 0 := by
  obtain ⟨f, -, -, rfl⟩ := hμ
  have : NeZero d := ⟨by omega⟩
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

lemma ae_distinct {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X) :
    ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → X i ω ≠ X j ω := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun ω h => absurd hij h
  have hind : IndepFun (X i) (X j) P := hX.indep.indepFun hij
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hX.measurable i).aemeasurable
    (hX.measurable j).aemeasurable).1 hind
  have hjlaw : P.map (X j) = P.map (X 0) := (hX.identDistrib j).map_eq
  have hdiag : MeasurableSet (Set.diagonal (Creation d)) := measurableSet_diagonal
  have hpm : Measurable (fun ω => (X i ω, X j ω)) := (hX.measurable i).prodMk (hX.measurable j)
  have h0 : P {ω | X i ω = X j ω} = 0 := by
    have : {ω | X i ω = X j ω} = (fun ω => (X i ω, X j ω)) ⁻¹' Set.diagonal (Creation d) := by
      ext ω; simp [Set.mem_diagonal_iff]
    rw [this, ← Measure.map_apply hpm hdiag, hmap, Measure.prod_apply hdiag]
    have : ∀ x : Creation d, (P.map (X j)) (Prod.mk x ⁻¹' Set.diagonal (Creation d)) = 0 := by
      intro x
      have : Prod.mk x ⁻¹' Set.diagonal (Creation d) = {x} := by
        ext y; simp [Set.mem_diagonal_iff, eq_comm]
      rw [this, hjlaw]
      exact law_singleton_zero hd _ hX.positiveDensity x
    simp [this]
  rw [ae_iff]
  simpa [hij] using h0

/-- sign of a Bool -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma clm_eq_sum {d : ℕ} (f : Creation d →L[ℝ] ℝ) (x : Creation d) :
    f x = ∑ k, x.ofLp k * f (EuclideanSpace.single k 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
  simp [map_sum, map_smul]

lemma cube_subset_convexHull {d : ℕ} (S : Set (Creation d)) (hS : S.Finite) (R : ℝ)
    (h : ∀ s : Fin d → Bool, ∃ p ∈ S, ∀ k, R < sgn (s k) * p.ofLp k)
    (y : Creation d) (hy : ∀ k, |y.ofLp k| ≤ R) : y ∈ convexHull ℝ S := by
  by_contra hyn
  obtain ⟨f, u, hfu, huy⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
    (hS.isCompact_convexHull ℝ).isClosed hyn
  set w : Fin d → ℝ := fun k => f (EuclideanSpace.single k 1)
  obtain ⟨p, hpS, hp⟩ := h (fun k => decide (0 ≤ w k))
  have h1 := hfu p (subset_convexHull ℝ S hpS)
  have key : f y ≤ f p := by
    rw [clm_eq_sum f y, clm_eq_sum f p]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpk := hp k
    have hyk := hy k
    change y.ofLp k * w k ≤ p.ofLp k * w k
    by_cases hw : 0 ≤ w k
    · simp only [sgn, hw, decide_true, if_true, one_mul] at hpk
      have : y.ofLp k ≤ R := (abs_le.1 hyk).2
      nlinarith
    · simp only [sgn, hw, decide_false, Bool.false_eq_true, if_false] at hpk
      push Not at hw
      have : -R ≤ y.ofLp k := (abs_le.1 hyk).1
      nlinarith
  linarith

lemma ae_hits {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (B : Set (Creation d)) (hB : MeasurableSet B) (hpos : 0 < (P.map (X 0)) B) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ i ≥ N, X i ω ∈ B := by
  rw [ae_all_iff]; intro N
  have hprob : IsProbabilityMeasure (P.map (X 0)) :=
    Measure.isProbabilityMeasure_map (hX.measurable 0).aemeasurable
  set q := (P.map (X 0)) Bᶜ with hq
  have hqlt : q < 1 := by
    rw [hq, prob_compl_eq_one_sub hB]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have hlaw : ∀ i, P (X i ⁻¹' Bᶜ) = q := by
    intro i
    rw [hq, ← (hX.identDistrib i).map_eq, Measure.map_apply (hX.measurable i) hB.compl]
  have hbound : ∀ m : ℕ, P {ω | ∀ i ≥ N, X i ω ∉ B} ≤ q ^ m := by
    intro m
    calc P {ω | ∀ i ≥ N, X i ω ∉ B} ≤ P (⋂ i ∈ Finset.Ico N (N + m), X i ⁻¹' Bᶜ) := by
          apply measure_mono
          intro ω hω
          simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
          intro i hi
          exact hω i (Finset.mem_Ico.1 hi).1
      _ = ∏ i ∈ Finset.Ico N (N + m), P (X i ⁻¹' Bᶜ) :=
          (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hX.indep) _ (fun i _ => hB.compl)
      _ = q ^ m := by
          rw [Finset.prod_congr rfl (fun i _ => hlaw i)]
          simp
  have hzero : P {ω | ∀ i ≥ N, X i ω ∉ B} = 0 :=
    le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hqlt) hbound)
      (zero_le)
  rw [ae_iff]
  simpa using hzero

lemma law_pos_of_open {d : ℕ} (μ : Measure (Creation d)) (hμ : HasPositiveDensity μ)
    (U : Set (Creation d)) (hU : IsOpen U) (hne : U.Nonempty) : 0 < μ U := by
  obtain ⟨f, hf, hfpos, rfl⟩ := hμ
  rw [pos_iff_ne_zero, Ne, withDensity_apply_eq_zero' hf.aemeasurable]
  have : {x | f x ≠ 0} ∩ U = U := by
    ext x; simp [(hfpos x).ne']
  rw [this]
  exact (hU.measure_pos volume hne).ne'

/-- the sign box -/
def signBox {d : ℕ} (R : ℝ) (s : Fin d → Bool) : Set (Creation d) :=
  {x | ∀ k, R < sgn (s k) * x.ofLp k}

lemma signBox_isOpen {d : ℕ} (R : ℝ) (s : Fin d → Bool) : IsOpen (signBox (d := d) R s) := by
  have : signBox (d := d) R s = ⋂ k, {x : Creation d | R < sgn (s k) * x.ofLp k} := by
    ext x; simp [signBox]
  rw [this]
  refine isOpen_iInter_of_finite fun k => ?_
  exact isOpen_lt continuous_const (continuous_const.mul ((PiLp.continuous_apply 2 _ k)))

lemma signBox_nonempty {d : ℕ} (R : ℝ) (s : Fin d → Bool) : (signBox (d := d) R s).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun k => sgn (s k) * (|R| + 1)), fun k => ?_⟩
  have h2 : sgn (s k) * sgn (s k) = 1 := by unfold sgn; split_ifs <;> norm_num
  simp only
  rw [← mul_assoc, h2, one_mul]
  linarith [le_abs_self R]

lemma ae_cover {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ N : ℕ, ∃ M : ℕ, ∀ y : Creation d, (∀ k, |y.ofLp k| ≤ R) →
      y ∈ convexHull ℝ ((fun i => X i ω) '' Set.Ico N M) := by
  have h : ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ s : Fin d → Bool, ∀ N : ℕ, ∃ i ≥ N, X i ω ∈ signBox (R : ℝ) s := by
    rw [ae_all_iff]; intro R; rw [ae_all_iff]; intro s
    exact ae_hits P X hX _ (signBox_isOpen _ s).measurableSet
      (law_pos_of_open _ hX.positiveDensity _ (signBox_isOpen _ s) (signBox_nonempty _ s))
  filter_upwards [h] with ω hω R N
  choose i hi1 hi2 using fun s => hω R s N
  refine ⟨Finset.univ.sup (fun s => i s + 1), fun y hy => ?_⟩
  refine cube_subset_convexHull _ ((Set.finite_Ico N _).image _) R (fun s => ?_) y hy
  refine ⟨X (i s) ω, ⟨i s, ⟨hi1 s, ?_⟩, rfl⟩, hi2 s⟩
  have := Finset.le_sup (f := fun s => i s + 1) (Finset.mem_univ s)
  omega

lemma subset_smul_of_zero_mem {d : ℕ} (S : Set (Creation d)) (hS : Convex ℝ S)
    (h0 : (0 : Creation d) ∈ S) (η : ℝ) (hη : 0 ≤ η) : S ⊆ (1 + η) • S := by
  intro z hz
  have hpos : (0 : ℝ) < 1 + η := by linarith
  have hmem : (1 + η)⁻¹ • z ∈ S :=
    hS.smul_mem_of_zero_mem h0 hz ⟨inv_nonneg.2 hpos.le, inv_le_one_of_one_le₀ (by linarith)⟩
  have := Set.smul_mem_smul_set (a := 1 + η) hmem
  rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this

lemma abs_coord_le_norm {d : ℕ} (x : Creation d) (k : Fin d) : |x.ofLp k| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x k
  simpa [Real.norm_eq_abs] using this

theorem hull_eventually {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0))) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (0 : Creation d) ∈ convexHull ℝ (corpus X n ω) ∧
      0 < volume (convexHull ℝ (corpus X n ω)) ∧
      ∀ c ∈ corpus X n ω, (1 - δ) • convexHull ℝ (corpus X n ω) ⊆
        convexHull ℝ (corpus X n ω \ {c}) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  set η : ℝ := δ / (1 - δ) with hηdef
  have h1δ : (0 : ℝ) < 1 - δ := by linarith
  have hη : 0 < η := div_pos hδ0 h1δ
  have hprod : (1 - δ) * (1 + η) = 1 := by
    rw [hηdef]; field_simp; ring
  filter_upwards [lemma_1 P X hX hult η hη, ae_distinct hd P X hX, ae_cover P X hX]
    with ω hL hD hC
  obtain ⟨N, hN⟩ := hL
  -- a radius bounding the first N points
  set R : ℕ := ⌈∑ i ∈ Finset.range N, ‖X i ω‖⌉₊ + 1 with hRdef
  have hR1 : (1 : ℝ) ≤ R := by rw [hRdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈∑ i ∈ Finset.range N, ‖X i ω‖⌉₊]
  have hRb : ∀ i < N, ∀ k, |(X i ω).ofLp k| ≤ R := by
    intro i hi k
    calc |(X i ω).ofLp k| ≤ ‖X i ω‖ := abs_coord_le_norm _ k
      _ ≤ ∑ i ∈ Finset.range N, ‖X i ω‖ :=
          Finset.single_le_sum (f := fun i => ‖X i ω‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_range.2 hi)
      _ ≤ ⌈∑ i ∈ Finset.range N, ‖X i ω‖⌉₊ := Nat.le_ceil _
      _ ≤ R := by rw [hRdef]; push_cast; linarith
  obtain ⟨M1, hM1⟩ := hC R N
  obtain ⟨M2, hM2⟩ := hC R M1
  have h0cube : ∀ k : Fin d, |(0 : Creation d).ofLp k| ≤ (R : ℝ) := by
    intro k; simp only [PiLp.zero_apply, abs_zero]; positivity
  have hNM1 : N < M1 := by
    by_contra h
    have := hM1 0 h0cube
    rw [Set.Ico_eq_empty (by omega), Set.image_empty, convexHull_empty] at this
    exact this
  have hM12 : M1 < M2 := by
    by_contra h
    have := hM2 0 h0cube
    rw [Set.Ico_eq_empty (by omega), Set.image_empty, convexHull_empty] at this
    exact this
  filter_upwards [eventually_ge_atTop M2] with n hn
  have hwin : ∀ a b : ℕ, b ≤ n → ∀ j, j ∉ Set.Ico a b →
      (fun i => X i ω) '' Set.Ico a b ⊆ corpus X n ω \ {X j ω} := by
    intro a b hb j hj x hx
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨⟨i, Set.mem_Iio.2 (by have := hi.2; omega), rfl⟩, ?_⟩
    simp only [Set.mem_singleton_iff]
    exact hD i j (fun h => hj (h ▸ hi))
  -- the cube lies in the hull of `C_n \ {X j}` for every `j`
  have hcube : ∀ j, ∀ y : Creation d, (∀ k, |y.ofLp k| ≤ R) →
      y ∈ convexHull ℝ (corpus X n ω \ {X j ω}) := by
    intro j y hy
    by_cases hj : j ∈ Set.Ico N M1
    · have hj2 : j ∉ Set.Ico M1 M2 := fun h => by have := h.1; have := hj.2; omega
      exact convexHull_mono (hwin M1 M2 hn j hj2) (hM2 y hy)
    · exact convexHull_mono (hwin N M1 (by omega) j hj) (hM1 y hy)
  have hCn : (fun i => X i ω) '' Set.Ico N M1 ⊆ corpus X n ω := by
    rintro x ⟨i, hi, rfl⟩
    exact ⟨i, Set.mem_Iio.2 (by have := hi.2; omega), rfl⟩
  refine ⟨convexHull_mono hCn (hM1 0 h0cube), ?_, ?_⟩
  · -- positive volume
    have hball : Metric.ball (0 : Creation d) 1 ⊆ convexHull ℝ (corpus X n ω) := by
      intro y hy
      refine convexHull_mono hCn (hM1 y fun k => ?_)
      have := abs_coord_le_norm y k
      have : ‖y‖ < 1 := by simpa using hy
      linarith
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 one_pos) (measure_mono hball)
  · rintro c ⟨j, hj, rfl⟩
    have hj' : j < n := hj
    set D := corpus X n ω \ {X j ω}
    have hDc : Convex ℝ (convexHull ℝ D) := convex_convexHull ℝ D
    have hD0 : (0 : Creation d) ∈ convexHull ℝ D := hcube j 0 h0cube
    have hT : Convex ℝ ((1 + η) • convexHull ℝ D) := hDc.smul _
    have hDT : convexHull ℝ D ⊆ (1 + η) • convexHull ℝ D :=
      subset_smul_of_zero_mem _ hDc hD0 η hη.le
    have hCT : corpus X n ω ⊆ (1 + η) • convexHull ℝ D := by
      rintro x ⟨i, hi, rfl⟩
      by_cases hij : i = j
      · subst hij
        by_cases hNi : N ≤ i
        · have h := hN i hNi
          have hsub : corpus X i ω ⊆ D := by
            rintro x ⟨i', hi', rfl⟩
            have hi'' : i' < i := hi'
            exact ⟨⟨i', Set.mem_Iio.2 (by omega), rfl⟩, hD i' i (by omega)⟩
          exact Set.smul_set_mono (convexHull_mono hsub) h
        · push Not at hNi
          exact hDT (hcube i _ (hRb i hNi))
      · exact hDT (subset_convexHull ℝ D ⟨⟨i, hi, rfl⟩, hD i j hij⟩)
    have hKT : convexHull ℝ (corpus X n ω) ⊆ (1 + η) • convexHull ℝ D := convexHull_min hCT hT
    calc (1 - δ) • convexHull ℝ (corpus X n ω) ⊆ (1 - δ) • ((1 + η) • convexHull ℝ D) :=
          Set.smul_set_mono hKT
      _ = convexHull ℝ D := by rw [smul_smul, hprod, one_smul]

end CreativeOwnership.HullAux

open CreativeOwnership in
theorem solution {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0))) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (0 : Creation d) ∈ convexHull ℝ (corpus X n ω) ∧
      0 < volume (convexHull ℝ (corpus X n ω)) ∧
      ∀ c ∈ corpus X n ω, (1 - δ) • convexHull ℝ (corpus X n ω) ⊆
        convexHull ℝ (corpus X n ω \ {c}) :=
  CreativeOwnership.HullAux.hull_eventually hd P X hX hult δ hδ
