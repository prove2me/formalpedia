-- Prove2me | solution 1 for CondGeoVerif.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T06:57:29.539536+00:00
-- url     : https://prove2.me/submissions/2e087984-5c1f-47de-b440-356c8ece732a

import Definitions.hex_e6.hex_c0.Def_CondGeoVerif_projClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
section A3Source0

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_matVec_continuous {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (matVec W) := by
  have h : matVec W = (fun x => W.toEuclideanLin x) := by
    funext x
    exact (Matrix.toEuclideanLin_apply W x).symm
  rw [h]
  exact W.toEuclideanLin.continuous_of_finiteDimensional

private theorem cg_transpose_adjoint {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Wᵀ.toEuclideanLin = W.toEuclideanLin.adjoint := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1

theorem cg_matVec_mul {m n p : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin p) ℝ) (x : Vec p) :
    matVec W (matVec V x) = matVec (W * V) x := by
  unfold matVec
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem cg_norm_frame {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) (t : Vec k) :
    ‖matVec W t‖ = ‖t‖ := by
  have hWt : Wᵀ * W = 1 := hW
  have hh : ⟪matVec W t, matVec W t⟫ = ⟪t, matVec Wᵀ (matVec W t)⟫ := by
    simpa only [Matrix.toEuclideanLin_apply, matVec] using
      (show ⟪W.toEuclideanLin t, W.toEuclideanLin t⟫ =
          ⟪t, Wᵀ.toEuclideanLin (W.toEuclideanLin t)⟫ by
        rw [cg_transpose_adjoint, LinearMap.adjoint_inner_right])
  rw [cg_matVec_mul, hWt] at hh
  have h1 : matVec (1 : Matrix (Fin k) (Fin k) ℝ) t = t := by simp [matVec]
  rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (matVec W t), norm_nonneg t]

theorem cg_gauss_frame_map {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) : (gauss d).map (matVec Wᵀ) = gauss k := by
  have hmeas : Measurable (matVec Wᵀ) := (cg_matVec_continuous Wᵀ).measurable
  letI : IsProbabilityMeasure ((gauss d).map (matVec Wᵀ)) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  calc
    charFun ((gauss d).map (matVec Wᵀ)) t = charFun (gauss d) (matVec W t) := by
      rw [charFun_apply, charFun_apply,
        integral_map hmeas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
      congr 1
      funext x
      have hh : ⟪matVec Wᵀ x, t⟫ = ⟪x, matVec W t⟫ := by
        simpa only [Matrix.toEuclideanLin_apply, matVec] using
          (show ⟪Wᵀ.toEuclideanLin x, t⟫ = ⟪x, W.toEuclideanLin t⟫ by
            rw [← LinearMap.adjoint_inner_right, ← cg_transpose_adjoint, Matrix.transpose_transpose])
      rw [hh]
    _ = charFun (gauss k) t := by rw [charFun_stdGaussian, charFun_stdGaussian, cg_norm_frame hW]

end CondGeoVerif

end A3Source0

section A3Source1

open Set MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace ENNReal NNReal

namespace CondGeoVerif

private noncomputable def cgRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    StrongDual ℝ (Vec n) :=
  innerSL ℝ (WithLp.toLp 2 (M i))

private theorem cgRow_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (x : Vec n) : cgRow M i x = matVec M x i := by
  rw [cgRow, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [matVec, Matrix.mulVec, dotProduct, mul_comm]

private theorem cgRow_integrable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Integrable (fun x : Vec n => (matVec M x i)^2) (gauss n) := by
  simp_rw [← cgRow_apply]
  have h : MemLp (cgRow M i) 2 (gauss n) :=
    (IsGaussian.memLp_two_id (μ := gauss n)).continuousLinearMap_comp (cgRow M i)
  exact h.integrable_sq

private theorem cgRow_square {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (∫ x, (matVec M x i)^2 ∂(gauss n)) = ∑ j, M i j ^ 2 := by
  simp_rw [← cgRow_apply]
  have h := variance_dual_stdGaussian (cgRow M i)
  rw [variance_eq_integral (cgRow M i).continuous.aemeasurable, integral_strongDual_stdGaussian] at h
  simpa only [sub_zero, cgRow, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq] using h

theorem cg_matVec_integrable_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun x => ‖matVec M x‖ ^ 2) (gauss n) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ (fun i _ => cgRow_integrable M i)

theorem cg_matVec_mean_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (∫ x, ‖matVec M x‖ ^ 2 ∂(gauss n)) = frob M ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => cgRow_integrable M i)]
  simp_rw [cgRow_square]
  rw [frob, Real.sq_sqrt (by positivity)]

theorem cg_frob_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frob Mᵀ = frob M := by
  unfold frob
  congr 1
  simpa [Matrix.transpose_apply] using
    (Finset.sum_comm (f := fun (i : Fin n) (j : Fin m) => M j i ^ 2))

theorem cg_matVec_sub {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) :
    matVec M x - matVec N x = matVec (M - N) x := by
  unfold matVec
  rw [Matrix.sub_mulVec]
  rfl

theorem cg_frame_tail {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) {r : ℝ≥0}
    (hr : 0 < r) :
    gauss d {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ≤
      ENNReal.ofReal (frob (W - W') ^ 2 / (r : ℝ) ^ 2) := by
  let M := (W - W')ᵀ
  let g : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (‖matVec M x‖ ^ 2)
  have hg : Measurable g := by
    exact (ENNReal.continuous_ofReal.measurable.comp
      ((cg_matVec_continuous M).norm.pow 2).measurable)
  have hpos : 0 < (r : ℝ) ^ 2 := by positivity
  have ht : {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ⊆
      {x | ENNReal.ofReal ((r : ℝ)^2) ≤ g x} := by
    intro x hx
    change (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x) at hx
    rw [edist_dist, dist_eq_norm, cg_matVec_sub, ← Matrix.transpose_sub] at hx
    change (r : ℝ≥0∞) < ENNReal.ofReal ‖matVec M x‖ at hx
    have hh : (r : ℝ) < ‖matVec M x‖ := by
      by_contra! h
      have hh' := ENNReal.ofReal_le_ofReal h
      exact hx.not_ge (by simpa using hh')
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ r.2 hh.le 2)
  refine (measure_mono ht).trans ?_
  refine (meas_ge_le_lintegral_div hg.aemeasurable (by positivity) ENNReal.ofReal_ne_top).trans_eq ?_
  change ((∫⁻ x, ENNReal.ofReal (‖matVec M x‖ ^ 2) ∂(gauss d)) /
      ENNReal.ofReal ((r : ℝ) ^ 2)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (cg_matVec_integrable_norm_sq M)
        (Filter.Eventually.of_forall fun x => sq_nonneg ‖matVec M x‖),
      cg_matVec_mean_norm_sq, cg_frob_transpose, ENNReal.ofReal_div_of_pos hpos]

end CondGeoVerif

end A3Source1

section A3Source2

open Set MeasureTheory
open scoped ENNReal NNReal

/-- Two variables with the same marginal can disagree in label only by
entering a small exceptional set or by being separated by a fixed distance. -/
theorem cg_compact_coupling {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
    (f : Y → Bool) (hf : Measurable f) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
      (u v : X → Y), Measurable u → Measurable v →
      μ.map u = ν → μ.map v = ν →
      μ {x | f (u x) ≠ f (v x)} ≤ (ε + ε) + (ε + ε) +
        μ {x | (r : ℝ≥0∞) < edist (u x) (v x)} := by
  let A : Set Y := f ⁻¹' {false}
  let B : Set Y := f ⁻¹' {true}
  have hA : MeasurableSet A := hf (measurableSet_singleton _)
  have hB : MeasurableSet B := hf (measurableSet_singleton _)
  obtain ⟨K, hKA, hK, hδK⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top ν A) he
  obtain ⟨L, hLB, hL, hδL⟩ := hB.exists_isCompact_sdiff_lt (measure_ne_top ν B) he
  have hdis : Disjoint K L := by
    refine Set.disjoint_left.mpr ?_
    intro x hxK hxL
    have h0 : f x = false := hKA hxK
    have h1 : f x = true := hLB hxL
    simp [h0] at h1
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist hK hL.isClosed hdis
  let bad : Set Y := (K ∪ L)ᶜ
  have hbad : MeasurableSet bad := (hK.isClosed.measurableSet.union hL.isClosed.measurableSet).compl
  have hsmall : ν bad ≤ ε + ε := by
    have hib : bad ⊆ (A \ K) ∪ (B \ L) := by
      intro x hx
      have hk : x ∉ K ∧ x ∉ L := by simpa [bad] using hx
      cases hfx : f x
      · exact Or.inl ⟨hfx, hk.1⟩
      · exact Or.inr ⟨hfx, hk.2⟩
    exact (measure_mono hib).trans ((measure_union_le _ _).trans (add_le_add hδK.le hδL.le))
  refine ⟨r, hr, ?_⟩
  intro X _ μ u v hu hv hum hvm
  have hsub : {x | f (u x) ≠ f (v x)} ⊆
      (u ⁻¹' bad ∪ v ⁻¹' bad) ∪ {x | (r : ℝ≥0∞) < edist (u x) (v x)} := by
    intro x hx
    by_cases hux : u x ∈ bad
    · exact Or.inl (Or.inl hux)
    by_cases hvx : v x ∈ bad
    · exact Or.inl (Or.inr hvx)
    have hux' : u x ∈ K ∨ u x ∈ L := by exact not_not.mp hux
    have hvx' : v x ∈ K ∨ v x ∈ L := by exact not_not.mp hvx
    change f (u x) ≠ f (v x) at hx
    rcases hux' with huK | huL <;> rcases hvx' with hvK | hvL
    · exact (hx ((show f (u x) = false from hKA huK).trans
        (show f (v x) = false from hKA hvK).symm)).elim
    · exact Or.inr (hsep _ huK _ hvL)
    · apply Or.inr
      change (r : ℝ≥0∞) < edist (u x) (v x)
      rw [edist_comm]
      exact hsep _ hvK _ huL
    · exact (hx ((show f (u x) = true from hLB huL).trans
        (show f (v x) = true from hLB hvL).symm)).elim
  have hx : μ (u ⁻¹' bad) = ν bad := by rw [← hum, Measure.map_apply hu hbad]
  have hy : μ (v ⁻¹' bad) = ν bad := by rw [← hvm, Measure.map_apply hv hbad]
  have hp : μ (u ⁻¹' bad ∪ v ⁻¹' bad) ≤ (ε + ε) + (ε + ε) := by
    calc
      _ ≤ μ (u ⁻¹' bad) + μ (v ⁻¹' bad) := measure_union_le _ _
      _ = ν bad + ν bad := congrArg₂ (· + ·) hx hy
      _ ≤ _ := add_le_add hsmall hsmall
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hp le_rfl))

end A3Source2

section A3Source3

open Set Filter
open scoped Topology

/-- Uniform small-scale control of bounded nonnegative values produces a
monotone envelope, with no restriction on the size of the index type. -/
theorem boundedEnvelope_of_uniform {I : Type*} (r p : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, r i ≤ δ → p i ≤ ε) :
    ∃ ω : ℝ → ℝ, MonotoneOn ω (Ici 0) ∧ (∀ s : ℝ, 0 ≤ s → 0 ≤ ω s ∧ ω s ≤ 1) ∧
      Tendsto ω (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ∀ i s, r i ≤ s → p i ≤ ω s := by
  let values (s : ℝ) : Set ℝ := {0} ∪ {x | ∃ i : I, r i ≤ s ∧ p i = x}
  have hzero (s : ℝ) : 0 ∈ values s := Or.inl (by simp)
  have hnonempty (s : ℝ) : (values s).Nonempty := ⟨0, hzero s⟩
  have hnested {s t : ℝ} (hst : s ≤ t) : values s ⊆ values t := by
    rintro x (hx | ⟨i, hi, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨i, hi.trans hst, rfl⟩
  have hbound (s : ℝ) : BddAbove (values s) := by
    refine ⟨1, ?_⟩
    rintro x (hx | ⟨i, hi, rfl⟩)
    · have h : x = 0 := hx
      simp [h]
    · exact (hp i).2
  have hlow (s : ℝ) : 0 ≤ sSup (values s) := le_csSup (hbound s) (hzero s)
  refine ⟨fun s => sSup (values s), ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    exact csSup_le_csSup (hbound t) (hnonempty s) (hnested hst)
  · intro s _
    refine ⟨hlow s, csSup_le (hnonempty s) ?_⟩
    exact (hbound s).elim fun b hb => by
      rintro x (hx | ⟨i, hi, rfl⟩)
      · have h : x = 0 := hx
        simp [h]
      · exact (hp i).2
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδp⟩ := hu (ε / 2) (by linarith)
    have hball : Metric.ball (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hball] with s hs
    have hs' : s ≤ δ := by
      have hh := Metric.mem_ball.mp hs
      rw [Real.dist_eq, sub_zero] at hh
      exact (le_abs_self s).trans hh.le
    have hupper : sSup (values s) ≤ ε / 2 := by
      refine csSup_le (hnonempty s) ?_
      rintro x (hx | ⟨i, hi, rfl⟩)
      · have h : x = 0 := hx
        linarith
      · exact hδp i (hi.trans hs')
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlow s)]
    linarith
  · intro i s h
    exact le_csSup (hbound s) (Or.inr ⟨i, h, rfl⟩)

end A3Source3

section A3Source4

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix ENNReal NNReal Topology

namespace CondGeoVerif

/-- **Lemma A.3 (Dimension-independent disagreement modulus)** (Chen, *The Conditional Geometry of
Statistical Verification*, manuscript, October 2026, sha256 07a66d18…, p.15 = PDF p.18). For a
Borel rule `f : ℝᵏ → {−1, 1}` there is a nondecreasing `ω_f : [0, ∞) → [0, 1]` with
`ω_f(s) → 0` as `s ↓ 0` such that, in every ambient dimension `d`, orthonormal `k`-frames `W, W'`
satisfy `P{f(WᵀX) ≠ f(W'ᵀX)} ≤ ω_f(‖W − W'‖_F)`, `X ∼ N(0, I_d)`. Consequently a Euclidean
`ρ`-net of a set of orthonormal frames is a prediction-disagreement `ω_f(ρ)`-net.

**Formalization Note** `ω_f` is chosen before `d`. The net clause is stated for every set of
orthonormal frames and every net of orthonormal frames, compact or not. -/
theorem lemma_A_3 {k : ℕ} (f : Vec k → Bool) (hf : Measurable f) :
    ∃ ω : ℝ → ℝ, MonotoneOn ω (Set.Ici 0) ∧ (∀ s : ℝ, 0 ≤ s → 0 ≤ ω s ∧ ω s ≤ 1) ∧
      Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ d : ℕ, ∀ W ∈ stiefel d k, ∀ W' ∈ stiefel d k,
        (gauss d {x | frameRule f W x ≠ frameRule f W' x}).toReal ≤ ω (frob (W - W'))) ∧
      (∀ d : ℕ, ∀ S Net : Set (Matrix (Fin d) (Fin k) ℝ), S ⊆ stiefel d k → Net ⊆ stiefel d k →
        ∀ ρ : ℝ, 0 ≤ ρ → (∀ W ∈ S, ∃ W' ∈ Net, frob (W - W') ≤ ρ) →
          ∀ W ∈ S, ∃ W' ∈ Net,
            (gauss d {x | frameRule f W x ≠ frameRule f W' x}).toReal ≤ ω ρ) := by
  let I := Σ d : ℕ, {W : Matrix (Fin d) (Fin k) ℝ // W ∈ stiefel d k} ×
    {W : Matrix (Fin d) (Fin k) ℝ // W ∈ stiefel d k}
  let r : I → ℝ := fun i => frob (i.2.1.val - i.2.2.val)
  let p : I → ℝ := fun i =>
    (gauss i.1 {x | frameRule f i.2.1.val x ≠ frameRule f i.2.2.val x}).toReal
  have hr (i : I) : 0 ≤ r i := Real.sqrt_nonneg _
  have hp (i : I) : 0 ≤ p i ∧ p i ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    change (gauss i.1 _).toReal ≤ 1
    rw [← ENNReal.toReal_one]
    apply ENNReal.toReal_mono (by simp)
    calc
      _ ≤ gauss i.1 Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, r i ≤ δ → p i ≤ ε := by
    intro ε hε
    let a := ENNReal.ofReal (ε / 8)
    have ha : a ≠ 0 := by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
    obtain ⟨b, hb, hcouple⟩ := cg_compact_coupling (gauss k) f hf ha
    let δ := (b : ℝ) * Real.sqrt (ε / 2)
    have hb' : (0 : ℝ) < (b : ℝ) := hb
    have hδ : 0 < δ := mul_pos hb' (Real.sqrt_pos.mpr (by linarith))
    refine ⟨δ, hδ, ?_⟩
    intro i hi
    let W := i.2.1.val
    let W' := i.2.2.val
    have hm := hcouple (gauss i.1) (matVec Wᵀ) (matVec W'ᵀ)
      (cg_matVec_continuous Wᵀ).measurable (cg_matVec_continuous W'ᵀ).measurable
      (cg_gauss_frame_map i.2.1.property) (cg_gauss_frame_map i.2.2.property)
    have hsq : frob (W - W') ^ 2 ≤ δ ^ 2 := by
      change frob (W - W') ≤ δ at hi
      have hh : 0 ≤ frob (W - W') := Real.sqrt_nonneg _
      nlinarith
    have htail : frob (W - W') ^ 2 / (b : ℝ)^2 ≤ ε / 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ δ ^ 2 := hsq
        _ = _ := by dsimp only [δ]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hbound := hm.trans (add_le_add le_rfl
      ((cg_frame_tail W W' hb).trans (ENNReal.ofReal_le_ofReal htail)))
    change (gauss i.1 {x | f (matVec Wᵀ x) ≠ f (matVec W'ᵀ x)}).toReal ≤ ε
    have htotal : (a + a) + (a + a) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      dsimp [a]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1 <;> ring
    rw [htotal] at hbound
    simpa [ENNReal.toReal_ofReal (le_of_lt hε)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  obtain ⟨ω, hmono, hb, hlim, henvelope⟩ := boundedEnvelope_of_uniform r p hr hp hu
  refine ⟨ω, hmono, hb, hlim, ?_, ?_⟩
  · intro d W hW W' hW'
    exact henvelope ⟨d, ⟨⟨W, hW⟩, ⟨W', hW'⟩⟩⟩ _ le_rfl
  · intro d S Net hS hN ρ hρ hnet W hW
    obtain ⟨W', hm, hd⟩ := hnet W hW
    exact ⟨W', hm, henvelope ⟨d, ⟨⟨W, hS hW⟩, ⟨W', hN hm⟩⟩⟩ ρ hd⟩

end CondGeoVerif


end A3Source4
open MeasureTheory ProjLikeRetr.Stiefel CondGeoVerif
open scoped Matrix ENNReal NNReal Topology

theorem solution {k : ℕ} (f : Vec k → Bool) (hf : Measurable f) :
    ∃ ω : ℝ → ℝ, MonotoneOn ω (Set.Ici 0) ∧ (∀ s : ℝ, 0 ≤ s → 0 ≤ ω s ∧ ω s ≤ 1) ∧
      Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ d : ℕ, ∀ W ∈ stiefel d k, ∀ W' ∈ stiefel d k,
        (gauss d {x | frameRule f W x ≠ frameRule f W' x}).toReal ≤ ω (frob (W - W'))) ∧
      (∀ d : ℕ, ∀ S Net : Set (Matrix (Fin d) (Fin k) ℝ), S ⊆ stiefel d k → Net ⊆ stiefel d k →
        ∀ ρ : ℝ, 0 ≤ ρ → (∀ W ∈ S, ∃ W' ∈ Net, frob (W - W') ≤ ρ) →
          ∀ W ∈ S, ∃ W' ∈ Net,
            (gauss d {x | frameRule f W x ≠ frameRule f W' x}).toReal ≤ ω ρ) := by
  exact CondGeoVerif.lemma_A_3 f hf
#print axioms solution
