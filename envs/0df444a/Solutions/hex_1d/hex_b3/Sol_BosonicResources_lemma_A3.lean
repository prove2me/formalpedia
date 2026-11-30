-- Prove2me | solution 1 for BosonicResources.lemma_A3
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T17:49:12.441628+00:00
-- url     : https://prove2.me/submissions/a4467efe-1866-467e-8604-8dc5c1354d7f

import Mathlib
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
import Theorems.hex_d6.hex_8a.Thm_MathlibGap_multivariateGaussian_map_toEuclideanLin
import Theorems.hex_6a.hex_51.Thm_BosonicResources_multivariateGaussian_density
import Theorems.hex_dc.hex_f9.Thm_BanditAlgorithm_pinsker_squared_event_difference
namespace GaussianRelativeLower

/-! The covariance estimate uses a clipped quadratic statistic on a common Gaussian
coupling. Its mean increment is nonnegative and its variance is controlled on both
experiments. A bounded sine statistic separately detects displacement of the means. -/

open MeasureTheory ProbabilityTheory MarkovChainCLT Set Filter
open scoped ENNReal

private lemma tv_event_bound {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set X} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ tvDist P Q := by
  unfold tvDist
  refine le_csSup ?_ ⟨A,hA,rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨s,_,rfl⟩
  change |P.real s - Q.real s| ≤ 1
  have h1 : P.real s ≤ 1 := measureReal_le_one
  have h2 : Q.real s ≤ 1 := measureReal_le_one
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := P) (s := s), measureReal_nonneg (μ := Q) (s := s)]

private lemma tv_eq_flip {X : Type*} [MeasurableSpace X] (P Q : Measure X) :
    tvDist P Q = tvDist Q P := by
  unfold tvDist
  congr 1
  ext r
  simp_rw [abs_sub_comm (P _).toReal]

private lemma tv_nonneg {X : Type*} [MeasurableSpace X] (P Q : Measure X) :
    0 ≤ tvDist P Q := by
  apply Real.sSup_nonneg
  rintro _ ⟨_,_,rfl⟩
  exact abs_nonneg _

/-- The layer-cake formula controls the expectation of any bounded [0,L]-valued statistic
by its range times total variation. -/
private lemma tv_test_bound {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : X → ℝ) (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L) (hf0 : ∀ x, 0 ≤ f x) (hfL : ∀ x, f x ≤ L) :
    ∫ x, f x ∂P - ∫ x, f x ∂Q ≤ L * tvDist P Q := by
  have hfint (μ : Measure X) [IsProbabilityMeasure μ] : Integrable f μ := by
    apply (integrable_const L).mono' hf.aestronglyMeasurable
    exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 x)] using hfL x
  let F (μ : Measure X) (t : ℝ) := μ.real {x | t ≤ f x}
  have hFi (μ : Measure X) [IsProbabilityMeasure μ] : IntegrableOn (F μ) (Ioc 0 L) := by
    have hanti : Antitone (F μ) := fun a b hab => measureReal_mono (fun _ h => hab.trans h)
    exact hanti.intervalIntegrable.1
  rw [(hfint P).integral_eq_integral_Ioc_meas_le (Eventually.of_forall hf0) (Eventually.of_forall hfL),
    (hfint Q).integral_eq_integral_Ioc_meas_le (Eventually.of_forall hf0) (Eventually.of_forall hfL)]
  change (∫ t in Ioc 0 L, F P t) - (∫ t in Ioc 0 L, F Q t) ≤ _
  rw [← integral_sub (hFi P) (hFi Q)]
  calc (∫ t in Ioc 0 L, F P t - F Q t) ≤ ∫ _t in Ioc 0 L, tvDist P Q := by
         apply integral_mono ((hFi P).sub (hFi Q)) (integrable_const _)
         intro t
         exact (le_abs_self _).trans (tv_event_bound P Q (measurableSet_le measurable_const hf))
       _ = _ := by simp [Real.volume_real_Ioc_of_le hL, smul_eq_mul]

private lemma tv_triangle {X : Type*} [MeasurableSpace X] (P Q R : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    tvDist P R ≤ tvDist P Q + tvDist Q R := by
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact (show |P.real s - R.real s| ≤ |P.real s-Q.real s|+|Q.real s-R.real s| from
      by simpa [Real.dist_eq] using dist_triangle (P.real s) (Q.real s) (R.real s)).trans
        (add_le_add (tv_event_bound P Q hs) (tv_event_bound Q R hs))

/-- Adding the same independent experiment does not increase total variation. -/
private lemma tv_prod_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) (R : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] : tvDist (P.prod R) (Q.prod R) ≤ tvDist P Q := by
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    let f (x : X) := R.real (Prod.mk x ⁻¹' s)
    have hf : Measurable f := ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hs)
    have hp (μ : Measure X) [IsProbabilityMeasure μ] : (μ.prod R).real s = ∫ x, f x ∂μ := by
      rw [measureReal_def, Measure.prod_apply hs]
      exact (integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
        (Eventually.of_forall fun _ => measure_lt_top _ _)).symm
    change |(P.prod R).real s - (Q.prod R).real s| ≤ _
    rw [hp P, hp Q, abs_le]
    have hPQ := tv_test_bound P Q f hf (L := 1) zero_le_one (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
    have hQP := tv_test_bound Q P f hf (L := 1) zero_le_one (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
    rw [tv_eq_flip Q P] at hQP
    constructor <;> linarith

private lemma tv_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : Measurable f) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist (P.map f) (Q.map f) ≤ tvDist P Q := by
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    exact tv_event_bound P Q (hf hs)

private lemma tv_prod_self_le {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist (P.prod P) (Q.prod Q) ≤ 2 * tvDist P Q := by
  have h := tv_map_le Prod.swap measurable_swap (P.prod Q) (Q.prod Q)
  simp only [Measure.prod_swap] at h
  linarith [tv_triangle (P.prod P) (Q.prod P) (Q.prod Q), tv_prod_bound P Q P,
    tv_prod_bound P Q Q]

private def clipTest (x : ℝ) : ℝ := min 15 (max 0 (x+7))

private lemma clip_mono : Monotone clipTest := fun _ _ h =>
  min_le_min_left _ (max_le_max_left _ (by linarith))

/-- A nonnegative increment admitting bounded quadratic moments can be detected by a
bounded scalar test, uniformly in the dimensions of the observations producing it. -/
private lemma clipped_comparison {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hpos : ∀ z, Y z ≤ X z)
    (hmean : ∫ z, X z - Y z ∂μ = s)
    (hW : ∫ z, (X z - Y z)^2 ∂μ ≤ 3*s^2)
    (hY2 : ∫ z, (Y z)^2 ∂μ ≤ 2)
    (hX2 : ∫ z, (X z-s)^2 ∂μ ≤ 2) :
    s ≤ 30 * tvDist (μ.map X) (μ.map Y) := by
  have hf : Measurable clipTest := by unfold clipTest; fun_prop
  have hf0 (t : ℝ) : 0 ≤ clipTest t := le_min (by norm_num) (le_max_left ..)
  have hf15 (t : ℝ) : clipTest t ≤ 15 := min_le_left .. 
  have : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have htest := tv_test_bound (μ.map X) (μ.map Y) clipTest hf (L := 15) (by norm_num) hf0 hf15
  rw [integral_map hX.aemeasurable hf.aestronglyMeasurable, integral_map hY.aemeasurable hf.aestronglyMeasurable] at htest
  let W (z : Ω) := X z-Y z
  have hwi : MemLp W 2 μ := hx.sub hy
  have hw0 (z) : 0 ≤ W z := sub_nonneg.mpr (hpos z)
  have hxsi : MemLp (fun z => X z - s) 2 μ := hx.sub (memLp_const _)
  have hpoint (z : Ω) :
      14*s * (W z - (clipTest (X z)-clipTest (Y z))) ≤
        (W z)^2 + s^2 * ((Y z)^2 + (X z-s)^2) := by
    have hdiff := sub_nonneg.mpr (clip_mono (hpos z))
    have hnon := mul_nonneg (show 0 ≤ 14*s by positivity) hdiff
    by_cases hlo : -7 ≤ Y z
    · by_cases hhi : X z ≤ 8
      · have hYf : clipTest (Y z) = Y z+7 := by
          simp [clipTest, max_eq_right (by linarith : 0 ≤ Y z+7),
            min_eq_right (by linarith [hpos z] : Y z+7 ≤ 15)]
        have hXf : clipTest (X z) = X z+7 := by
          simp [clipTest, max_eq_right (by linarith [hpos z] : 0 ≤ X z+7),
            min_eq_right (by linarith : X z+7 ≤ 15)]
        rw [hYf,hXf]
        dsimp [W]
        nlinarith [sq_nonneg (s * Y z), sq_nonneg (s * (X z-s)), sq_nonneg (X z-Y z)]
      · have hg : 0 ≤ s * W z * (X z-s-7) := by
          apply mul_nonneg (mul_nonneg hs0.le (hw0 z)); linarith
        nlinarith only [sq_nonneg (W z - s*(X z-s)),sq_nonneg (s*Y z),hg,hnon]
    · have hg : 0 ≤ s * W z * (-Y z-7) := by
        apply mul_nonneg (mul_nonneg hs0.le (hw0 z)); linarith
      nlinarith only [sq_nonneg (W z + s*Y z),sq_nonneg (s*(X z-s)),hg,hnon]
  have hclip (Z : Ω → ℝ) (hZ : Measurable Z) : Integrable (fun z => clipTest (Z z)) μ :=
    (integrable_const (15 : ℝ)).mono' ((hf.comp hZ).aestronglyMeasurable) (Eventually.of_forall
      fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using hf15 (Z z))
  have hwL1 := hwi.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hcl : Integrable (fun z => clipTest (X z)-clipTest (Y z)) μ := (hclip X hX).sub (hclip Y hY)
  have hw2 := (memLp_two_iff_integrable_sq hwi.1).mp hwi
  have hy2 := (memLp_two_iff_integrable_sq hy.1).mp hy
  have hx2 := (memLp_two_iff_integrable_sq hxsi.1).mp hxsi
  have hyxs : Integrable (fun z => (Y z)^2+(X z-s)^2) μ := hy2.add hx2
  have hh := integral_mono ((hwL1.sub hcl).const_mul (14*s))
    (hw2.add (hyxs.const_mul (s^2))) hpoint
  change (∫ z, 14*s*(W z-(clipTest (X z)-clipTest (Y z))) ∂μ) ≤
      (∫ z, (W z)^2 + s^2*((Y z)^2+(X z-s)^2) ∂μ) at hh
  rw [integral_const_mul, integral_sub hwL1 hcl, integral_sub (hclip X hX) (hclip Y hY),
      integral_add hw2 (hyxs.const_mul (s^2)),
      integral_const_mul, integral_add hy2 hx2] at hh
  change ∫ z, W z ∂μ = s at hmean
  change ∫ z, (W z)^2 ∂μ ≤ _ at hW
  rw [hmean] at hh
  have hsum : s^2 * ((∫ z, (Y z)^2 ∂μ)+(∫ z, (X z-s)^2 ∂μ)) ≤ s^2*4 :=
    mul_le_mul_of_nonneg_left (by linarith only [hY2,hX2]) (sq_nonneg _)
  have hlin : s ≤ 2*((∫ z, clipTest (X z) ∂μ) - ∫ z, clipTest (Y z) ∂μ) := by
    apply (le_of_mul_le_mul_left ?_ hs0)
    nlinarith only [hh, hW, hsum]
  linarith

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped ENNReal

private lemma normal_mom_four :
    ∫ x, x^4 ∂gaussianReal 0 1 = 3 := by
  have h0 : (0:ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by simp
  have H := iteratedDeriv_mgf_zero h0 4
  rw [mgf_id_gaussianReal] at H
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at H
  change _ = ∫ x, x^4 ∂gaussianReal 0 1 at H
  rw [← H]
  let E (t : ℝ) := Real.exp (t^2/2)
  have DE (t : ℝ) : HasDerivAt E (t * E t) t := by
    change HasDerivAt (fun x : ℝ => Real.exp (x^2/2)) _ t
    convert (((hasDerivAt_id t).pow 2).div_const 2).exp using 1 <;> simp [E] <;> ring
  have d1 : deriv E = fun x => x * E x := funext fun t => (DE t).deriv
  have d2 : deriv (fun x => x * E x) = fun x => (1+x^2)*E x := by
    ext t
    apply ((hasDerivAt_id t).mul (DE t)).deriv.trans
    dsimp
    ring
  have d3 : deriv (fun x => (1+x^2)*E x) = fun x => (3*x+x^3)*E x := by
    ext t
    apply ((((hasDerivAt_id t).pow 2).const_add 1).mul (DE t)).deriv.trans
    dsimp
    ring
  have d4 : deriv (fun x => (3*x+x^3)*E x) 0 = 3 := by
    apply (((((hasDerivAt_id (0:ℝ)).const_mul 3).add ((hasDerivAt_id 0).pow 3)).mul (DE 0)).deriv.trans)
    norm_num [E]
  change iteratedDeriv 4 E 0 = 3
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, d1, d2, d3, d4]

private lemma normal_mom_two : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := @variance_id_gaussianReal 0 1
  rw [variance_eq_integral] at h
  · simpa using h
  · exact measurable_id.aemeasurable

private lemma normal_var_sq :
    Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] = 2 := by
  have hh : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    apply Integrable.of_integral_ne_zero
    change (∫ x, (x^2)^2 ∂gaussianReal 0 1) ≠ 0
    simp_rw [← pow_mul]
    norm_num [normal_mom_four]
  rw [variance_eq_sub hh, normal_mom_two]
  change (∫ x : ℝ, (x^2)^2 ∂gaussianReal 0 1) - 1^2 = 2
  simp_rw [← pow_mul]
  norm_num [normal_mom_four]

private noncomputable def zlaw (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι => gaussianReal 0 1)
private instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (zlaw ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

private def qstat {ι : Type} [Fintype ι] (c : ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, c i * ((z i)^2-1)

private lemma qstat_mom {ι : Type} [Fintype ι] (c : ι → ℝ) :
    MemLp (qstat c) 2 (zlaw ι) ∧ (∫ z, qstat c z ∂zlaw ι) = 0 ∧
      ∀ b : ℝ, ∫ z, (qstat c z+b)^2 ∂zlaw ι = 2*(∑ i, c i^2)+b^2 := by
  classical
  let γ := gaussianReal 0 1
  have hs : MemLp (fun x : ℝ => x^2) 2 γ := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    apply Integrable.of_integral_ne_zero
    change (∫ x, (x^2)^2 ∂gaussianReal 0 1) ≠ 0
    simp_rw [← pow_mul]
    norm_num [normal_mom_four]
  let f (i : ι) (x : ℝ) := c i*(x^2-1)
  have hi (i : ι) : MemLp (f i) 2 γ := (hs.sub (memLp_const _)).const_mul _
  have h1 (i : ι) : ∫ x, f i x ∂γ = 0 := by
    change ∫ x, c i*(x^2-1) ∂gaussianReal 0 1 = 0
    rw [integral_const_mul, integral_sub (hs.integrable (by norm_num)) (integrable_const _), normal_mom_two]
    simp
  have h2 (i : ι) : Var[f i; γ] = 2*c i^2 := by
    rw [show f i = fun x : ℝ => c i * (x^2-1) from rfl, variance_const_mul,
      variance_sub_const hs.1 _, normal_var_sq]
    ring
  have hmp (i : ι) : MeasurePreserving (fun z : ι → ℝ => z i) (zlaw ι) γ := measurePreserving_eval _ _
  have hmeas (i : ι) : MemLp (fun z : ι → ℝ => f i (z i)) 2 (zlaw ι) := (hi i).comp_measurePreserving (hmp i)
  have hq : MemLp (qstat c) 2 (zlaw ι) := by
    exact memLp_finsetSum Finset.univ (fun i _ => hmeas i)
  have hzero : ∫ z, qstat c z ∂zlaw ι = 0 := by
    unfold qstat
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i _
      change (∫ z, f i (z i) ∂zlaw ι) = 0
      rw [← integral_map (hmp i).measurable.aemeasurable (by rw [(hmp i).map_eq]; exact (hi i).1), (hmp i).map_eq, h1 i]
    · exact fun i _ => (hmeas i).integrable (by norm_num)
  refine ⟨hq,hzero, fun b => ?_⟩
  have hvar : Var[qstat c; zlaw ι] = 2*∑ i, c i^2 := by
    have H := variance_sum_pi (μ := fun _ : ι => γ) hi
    simp only [h2, ← Finset.mul_sum] at H
    rw [show qstat c = ∑ i, (fun z : ι → ℝ => f i (z i)) by ext z; simp [qstat,f]]
    exact H
  have hqb : MemLp (fun z => qstat c z+b) 2 (zlaw ι) := hq.add (memLp_const _)
  have ht := variance_eq_sub hqb
  rw [variance_add_const hq.1 b, hvar] at ht
  change _ = (∫ z, (qstat c z+b)^2 ∂zlaw ι) - (∫ z, qstat c z+b ∂zlaw ι)^2 at ht
  rw [integral_add (hq.integrable (by norm_num)) (integrable_const _), hzero] at ht
  simpa using (eq_add_of_sub_eq ht.symm)

open Matrix Finset
open scoped Matrix MatrixOrder BigOperators

/-- Simultaneous diagonalization of two positive definite real quadratic forms by congruence. -/
private lemma sim_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (T : Matrix ι ι ℝ) (eig : ι → ℝ), IsUnit T ∧ (∀ i, 0 < eig i) ∧
      A = T * diagonal eig * Tᴴ ∧ B = T * Tᴴ := by
  let W := CFC.sqrt B
  have hW : W.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt B hB.isStrictlyPositive)
  have hW2 : W * W = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  let H := W⁻¹ * A * W⁻¹
  have hH : H.PosDef := by
    have h := hA.conjTranspose_mul_mul_same (B := W⁻¹)
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hW.isUnit))
    simpa only [hW.inv.isHermitian.eq] using h
  let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
  have hU : IsUnit U := Unitary.isUnit_coe
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hs : H = U * diagonal hH.isHermitian.eigenvalues * Uᴴ := by
    have spec := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at spec
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using spec
  refine ⟨W * U, hH.isHermitian.eigenvalues, hW.isUnit.mul hU, hH.eigenvalues_pos, ?_, ?_⟩
  · calc A = W * H * W := by
           dsimp [H]
           rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc W, Matrix.mul_nonsing_inv W hWd, Matrix.one_mul,
             Matrix.nonsing_inv_mul_cancel_right _ _ hWd]
         _ = _ := by
           conv_lhs => rw [hs]
           rw [Matrix.conjTranspose_mul, hW.isHermitian.eq]
           simp only [Matrix.mul_assoc]
  · rw [← hW2, Matrix.conjTranspose_mul, hW.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU2, Matrix.one_mul]

private lemma relative_trace_spectrum {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B T : Matrix ι ι ℝ) (eig : ι → ℝ) (hT : IsUnit T)
    (hA : A = T * diagonal eig * Tᴴ) (hB : B = T * Tᴴ) :
    (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace = ∑ i, (eig i - 1)^2 := by
  have hTd := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hT'd := (Matrix.isUnit_iff_isUnit_det Tᴴ).mp (by simpa using hT)
  have hminus : A-B = T * diagonal (fun i => eig i - 1) * Tᴴ := by
    rw [hA, hB, ← Matrix.diagonal_sub, Matrix.diagonal_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hrel : B⁻¹ * (A-B) = (Tᴴ)⁻¹ * diagonal (fun i => eig i - 1) * Tᴴ := by
    rw [hminus, hB, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hTd]
  rw [Matrix.mul_assoc (B⁻¹ * (A-B)), hrel]
  let D := diagonal (fun i => eig i - 1)
  change ((Tᴴ)⁻¹ * D * Tᴴ * ((Tᴴ)⁻¹ * D * Tᴴ)).trace = _
  have h : (Tᴴ)⁻¹ * D * Tᴴ * ((Tᴴ)⁻¹ * D * Tᴴ) = (Tᴴ)⁻¹ * (D * D) * Tᴴ := by
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT'd]
  rw [h, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hT'd, Matrix.one_mul]
  simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]

open MeasureTheory ProbabilityTheory Matrix MarkovChainCLT Set
open scoped ENNReal InnerProductSpace Matrix

private lemma gauss_change_mean {d : ℕ} (u z : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) :
    (multivariateGaussian u A).map (fun x => x+z) = multivariateGaussian (u+z) A := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_add_const, charFun_multivariateGaussian hA.posSemidef,
    charFun_multivariateGaussian hA.posSemidef, ← Complex.exp_add,
    inner_add_right, real_inner_comm z t]
  congr 1
  push_cast
  ring

private lemma gauss_sample_difference {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) :
    let P := multivariateGaussian u A
    (P.prod P).map (fun xy => (Real.sqrt 2)⁻¹ • (xy.1-xy.2)) = multivariateGaussian 0 A := by
  dsimp only
  let P := multivariateGaussian u A
  let c := (Real.sqrt 2)⁻¹
  have hc : c*c = 1/2 := by
    dsimp [c]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  apply Measure.ext_of_charFun
  funext t
  let e (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :=
    Complex.exp (↑(inner ℝ x v) * Complex.I)
  have hpair (xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      e (c • (xy.1-xy.2)) t = e xy.1 (c • t) * e xy.2 (-(c • t)) := by
    dsimp [e]
    rw [← Complex.exp_add, real_inner_smul_left, inner_sub_left, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
    congr 1
    push_cast
    ring
  have hchar : charFun ((P.prod P).map (fun xy => c • (xy.1-xy.2))) t =
      charFun P (c • t) * charFun P (-(c • t)) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    change (∫ xy, e (c • (xy.1-xy.2)) t ∂(P.prod P)) = _
    simp_rw [hpair]
    exact integral_prod_mul (fun x => e x (c • t)) (fun x => e x (-(c • t)))
  have hquad : (c • t).ofLp ⬝ᵥ (A *ᵥ (c • t).ofLp) = (t.ofLp ⬝ᵥ (A *ᵥ t.ofLp))/2 := by
    simp only [WithLp.ofLp_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [← mul_assoc, hc]
    ring
  rw [hchar, charFun_neg, charFun_multivariateGaussian hA.posSemidef,
    charFun_multivariateGaussian hA.posSemidef]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, map_sub, map_mul,
    Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat, hquad]
  push_cast
  ring

private lemma gauss_diag_from_normals {d : ℕ} (eig : Fin d → ℝ) (he : ∀ i, 0 ≤ eig i) :
    let H := fun z : Fin d → ℝ => WithLp.toLp 2 (fun i => Real.sqrt (eig i) * z i)
    (zlaw (Fin d)).map H = multivariateGaussian 0 (diagonal eig) := by
  dsimp only
  let D := diagonal (fun i => Real.sqrt (eig i))
  let L := (Matrix.toEuclideanLin D).toContinuousLinearMap
  have ho := MathlibGap.multivariateGaussian_map_toEuclideanLin (1:Matrix (Fin d) (Fin d) ℝ)
    Matrix.PosSemidef.one D
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)] at ho
  have hD : D * (1:Matrix (Fin d) (Fin d) ℝ) * Dᵀ = diagonal eig := by
    simp only [D, Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (he i)
  rw [hD] at ho
  convert ho using 2
  · ext z i
    simp [D,Matrix.toLpLin_apply,Matrix.mulVec_diagonal]
  · rfl

open MeasureTheory ProbabilityTheory Set Finset MarkovChainCLT
open scoped ENNReal

/-- Simultaneously bounds the fluctuations of the centered quadratic statistic in both
experiments and makes its difference a sum of nonnegative coordinate squares. -/
private lemma choose_quadratic_weights {ι : Type} [Fintype ι] (eig : ι → ℝ) (hpos : ∀ i, 0 < eig i) :
    let rel := fun i => (eig i-1) / max 1 (eig i)
    let D := Real.sqrt (∑ i, rel i ^ 2)
    0 < D → ∃ w : ι → ℝ, (∑ i, (w i)^2) ≤ 1 ∧ (∑ i, (w i*eig i)^2) ≤ 1 ∧
      (∀ i, 0 ≤ w i*(eig i-1)) ∧ ∑ i, w i*(eig i-1) = min D 1 := by
  dsimp only
  let m (i : ι) := max 1 (eig i)
  let rel (i : ι) := (eig i - 1) / m i
  let D := Real.sqrt (∑ i, rel i^2)
  intro hD'
  have hD : 0 < D := hD'
  have hD2 : D^2 = ∑ i, rel i^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let k := D * max 1 D
  have hM : (1:ℝ) ≤ max 1 D := le_max_left _ _
  have hk : 0 < k := mul_pos hD (lt_of_lt_of_le zero_lt_one hM)
  have hDk : D ≤ k := by dsimp [k]; nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hM)]
  have hm (i : ι) : 1 ≤ m i := le_max_left .. 
  have hm0 (i : ι) : 0 < m i := lt_of_lt_of_le zero_lt_one (hm i)
  have hem (i : ι) : eig i ≤ m i := le_max_right .. 
  let v (i : ι) := rel i / k
  let w (i : ι) := v i / m i
  have hv : ∑ i, (v i)^2 ≤ 1 := by
    dsimp [v]
    simp_rw [div_pow]
    rw [← Finset.sum_div, ← hD2]
    exact (div_le_one (sq_pos_of_pos hk)).mpr (by nlinarith [mul_self_le_mul_self hD.le hDk])
  have hsmall (i : ι) : |w i| ≤ |v i| := by
    rw [show w i = v i/m i from rfl,abs_div,abs_of_pos (hm0 i)]
    exact (div_le_iff₀ (hm0 i)).mpr (by nlinarith [mul_nonneg (abs_nonneg (v i)) (sub_nonneg.mpr (hm i))])
  have hbig (i : ι) : |w i*eig i| ≤ |v i| := by
    rw [abs_mul,abs_of_pos (hpos i),show w i = v i/m i from rfl,abs_div,abs_of_pos (hm0 i), div_mul_eq_mul_div]
    exact (div_le_iff₀ (hm0 i)).mpr (by nlinarith [mul_nonneg (abs_nonneg (v i)) (sub_nonneg.mpr (hem i))])
  have hwi (i : ι) : w i * (eig i - 1) = (rel i)^2 / k := by
    dsimp [w,v,rel]
    ring
  refine ⟨w, (Finset.sum_le_sum (fun i _ => (sq_le_sq).mpr (hsmall i))).trans hv,
    (Finset.sum_le_sum (fun i _ => (sq_le_sq).mpr (hbig i))).trans hv, ?_, ?_⟩
  · intro i
    rw [hwi]
    positivity
  · simp_rw [hwi]
    rw [← Finset.sum_div, ← hD2, Real.sqrt_sq hD.le]
    change D^2 / (D*max 1 D) = min D 1
    by_cases h : D ≤ 1
    · rw [max_eq_left h,min_eq_left h]; field_simp
    · rw [max_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge h)]; field_simp

private lemma weighted_sample_comparison {ι : Type} [Fintype ι]
    (eig w : ι → ℝ) (he : ∀ i, 0 ≤ eig i)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (h1 : ∑ i, (w i)^2 ≤ 1) (h2 : ∑ i, (w i*eig i)^2 ≤ 1)
    (hc0 : ∀ i, 0 ≤ w i*(eig i-1)) (hs : ∑ i, w i*(eig i-1) = s) :
    s ≤ 30 * tvDist ((zlaw ι).map (fun z => qstat w (fun i => Real.sqrt (eig i)*z i)))
         ((zlaw ι).map (qstat w)) := by
  let X (z : ι → ℝ) := qstat w (fun i => Real.sqrt (eig i)*z i)
  let Y := qstat w
  let a (i : ι) := w i * eig i
  let c (i : ι) := w i * (eig i-1)
  have hX (z : ι → ℝ) : X z = qstat a z + s := by
    dsimp [X,qstat,a]
    rw [← hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (he i)]
    ring
  have hXY (z : ι → ℝ) : X z-Y z = (∑ i, c i*(z i)^2) := by
    rw [hX, ← hs]
    dsimp [Y,qstat,c,a]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hW (z : ι → ℝ) : X z-Y z = qstat c z+s := by
    rw [hXY, ← hs]
    dsimp [qstat,c]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcs : ∑ i, (c i)^2 ≤ s^2 := by
    rw [← hs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hc0 i)
  obtain ⟨haL, _, haint⟩ := qstat_mom a
  obtain ⟨hYL, _, hyint⟩ := qstat_mom w
  obtain ⟨hcL, hcint, hcw⟩ := qstat_mom c
  have hXm : Measurable X := by dsimp [X,qstat]; fun_prop
  have hYm : Measurable Y := by
    change Measurable (fun z : ι → ℝ => ∑ i, w i*((z i)^2-1))
    fun_prop
  have hXL : MemLp X 2 (zlaw ι) := by
    rw [show X = fun z => qstat a z+s from funext hX]
    exact haL.add (memLp_const _)
  apply clipped_comparison (zlaw ι) X Y hXm hYm hXL hYL s hs0 hs1
  · intro z
    apply sub_nonneg.mp
    rw [hXY]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (sq_nonneg _)
  · simp_rw [hW]
    rw [integral_add (hcL.integrable (by norm_num)) (integrable_const _), hcint]
    simp
  · simp_rw [hW]
    rw [hcw s]
    nlinarith only [hcs]
  · have hh := hyint 0
    dsimp [Y]
    simpa using (hh.le.trans (by linarith only [h1] : 2 * ∑ i, w i ^ 2 + (0:ℝ)^2 ≤ 2))
  · simp_rw [hX, add_sub_cancel_right]
    have hh := haint 0
    simpa [a] using (hh.le.trans (by dsimp [a]; linarith only [h2] : 2 * ∑ i, a i^2 + (0:ℝ)^2 ≤ 2))

open MeasureTheory ProbabilityTheory MarkovChainCLT Matrix
open scoped ENNReal Matrix InnerProductSpace

private lemma gauss_sin_stat {d : ℕ} (u t : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) :
    ∫ x, Real.sin (inner ℝ x t) ∂multivariateGaussian u A =
      Real.exp (-(t.ofLp ⬝ᵥ (A *ᵥ t.ofLp))/2) * Real.sin (inner ℝ t u) := by
  let P := multivariateGaussian u A
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin d) => Complex.exp (↑(inner ℝ x t) * Complex.I)) P := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun _ => by simp
  have him := integral_im hi
  change (∫ x, (Complex.exp (↑(inner ℝ x t) * Complex.I)).im ∂P) = (charFun P t).im at him
  simp only [Complex.exp_ofReal_mul_I_im] at him
  rw [him, charFun_multivariateGaussian hA.posSemidef]
  rw [Complex.exp_im]
  simp [neg_div]

private lemma mean_test {d : ℕ} (u v t : EuclideanSpace ℝ (Fin d))
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    Real.exp (-(t.ofLp ⬝ᵥ (B *ᵥ t.ofLp))/2) * Real.sin (inner ℝ t (v-u)) ≤
       2 * tvDist (multivariateGaussian u A) (multivariateGaussian v B) := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) A
  let Q := multivariateGaussian (v-u) B
  let f (x : EuclideanSpace ℝ (Fin d)) := 1+Real.sin (inner ℝ x t)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have h := tv_test_bound Q P f hf (L:=2) (by norm_num)
    (fun x => by dsimp [f]; linarith [Real.neg_one_le_sin (inner ℝ x t)])
    (fun x => by dsimp [f]; linarith [Real.sin_le_one (inner ℝ x t)])
  have hint (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    Integrable (fun x => Real.sin (inner ℝ x t)) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (inner ℝ x t)
  dsimp only [f] at h
  rw [integral_add (integrable_const _) (hint Q), integral_add (integrable_const _) (hint P),
    gauss_sin_stat _ _ _ hB, gauss_sin_stat _ _ _ hA] at h
  simp [measureReal_def] at h
  have hd := tv_map_le (fun x : EuclideanSpace ℝ (Fin d) => x + (-u)) (by fun_prop)
       (multivariateGaussian u A) (multivariateGaussian v B)
  rw [gauss_change_mean _ _ _ hA, gauss_change_mean _ _ _ hB, add_neg_cancel, ← sub_eq_add_neg] at hd
  rw [tv_eq_flip Q P] at h
  change tvDist P Q ≤ _ at hd
  linarith

private lemma mean_displacement_bound {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (hsmall : tvDist (multivariateGaussian u A) (multivariateGaussian v B) ≤ 1/600) :
    Real.sqrt ((v.ofLp-u.ofLp) ⬝ᵥ (B⁻¹ *ᵥ (v.ofLp-u.ofLp))) ≤
       8 * tvDist (multivariateGaussian u A) (multivariateGaussian v B) := by
  let z := v.ofLp-u.ofLp
  let g := B⁻¹ *ᵥ z
  let r := Real.sqrt (z ⬝ᵥ g)
  let tv := tvDist (multivariateGaussian u A) (multivariateGaussian v B)
  have htv : 0 ≤ tv := tv_nonneg _ _
  have hz : 0 ≤ z ⬝ᵥ g := by simpa [g] using hB.inv.posSemidef.dotProduct_mulVec_nonneg z
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r^2 = z ⬝ᵥ g := Real.sq_sqrt hz
  change r ≤ 8*tv
  by_cases hzero : r = 0
  · rw [hzero]; positivity
  have hr0 := lt_of_le_of_ne hr (Ne.symm hzero)
  let m := max 1 r
  let k := 1/(r*m)
  let t := WithLp.toLp 2 (k • g)
  have hm : 1 ≤ m := le_max_left ..
  have hmp : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hBg : B *ᵥ g = z := by
    rw [show g = B⁻¹ *ᵥ z from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit), Matrix.one_mulVec]
  have hangle : inner ℝ t (v-u) = r/m := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change z ⬝ᵥ star (k • g) = _
    rw [star_trivial,dotProduct_smul,smul_eq_mul,← hsq]
    dsimp [k]
    field_simp
  have hvar : t.ofLp ⬝ᵥ (B *ᵥ t.ofLp) = (1/m)^2 := by
    change (k • g) ⬝ᵥ (B *ᵥ (k • g)) = _
    rw [Matrix.mulVec_smul, smul_dotProduct,dotProduct_smul, hBg, smul_eq_mul,smul_eq_mul,dotProduct_comm g z, ← hsq]
    dsimp [k]
    field_simp
  have ha0 : 0 ≤ r/m := div_nonneg hr hmp.le
  have ha1 : r/m ≤ 1 := (div_le_one hmp).mpr (le_max_right ..)
  have hm1 : 0 ≤ 1/m := by positivity
  have hm2 : 1/m ≤ 1 := (div_le_one hmp).mpr hm
  have hv : (1/m)^2 ≤ 1 := by nlinarith [mul_self_le_mul_self hm1 hm2]
  have he : (1/2:ℝ) ≤ Real.exp (-((1/m)^2)/2) := by linarith [Real.add_one_le_exp (-((1/m)^2)/2)]
  have hsin : (r/m)/2 ≤ Real.sin (r/m) := by
    have ht := Real.abs_sub_sin_le (r/m)
    rw [abs_of_nonneg ha0] at ht
    have hcube : (r/m)^3 ≤ r/m := by nlinarith [mul_le_mul_of_nonneg_left (mul_self_le_mul_self ha0 ha1) ha0]
    linarith [le_abs_self (r/m - Real.sin (r/m))]
  have htest := mean_test u v t A B hA hB
  rw [hangle,hvar] at htest
  change _ ≤ 2*tv at htest
  have hlow : (1/2)*(r/m/2) ≤ Real.exp (-((1/m)^2)/2) * Real.sin (r/m) :=
    mul_le_mul he hsin (by positivity) (Real.exp_nonneg _)
  have hscale : r/m ≤ 8*tv := by linarith
  by_cases h : r ≤ 1
  · simpa [m,max_eq_left h] using hscale
  · have h' : 1 ≤ r := le_of_not_ge h
    have hh : r/m = 1 := by simp [m, max_eq_right h', hzero]
    rw [hh] at hscale
    change tv ≤ 1/600 at hsmall
    linarith

open MeasureTheory ProbabilityTheory Matrix MarkovChainCLT Set Finset
open scoped ENNReal Matrix MatrixOrder InnerProductSpace

private lemma relative_eig_tv {d : ℕ} (eig : Fin d → ℝ) (hpos : ∀ i, 0 < eig i) :
    let rel := fun i => (eig i-1)/max 1 (eig i)
    min (Real.sqrt (∑ i, rel i^2)) 1 ≤ 30 * tvDist (multivariateGaussian 0 (diagonal eig))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let D := Real.sqrt (∑ i, ((eig i-1)/max 1 (eig i))^2)
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (diagonal eig)
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1
  change min D 1 ≤ 30*tvDist P Q
  by_cases hD : 0 < D
  · obtain ⟨w,hw1,hw2,hc,hs⟩ := choose_quadratic_weights eig hpos hD
    have h := weighted_sample_comparison eig w (fun i => (hpos i).le) _ (lt_min hD zero_lt_one)
      (min_le_right D 1) hw1 hw2 hc hs
    let F (x : EuclideanSpace ℝ (Fin d)) := qstat w x.ofLp
    have hf : Measurable F := by unfold F qstat; fun_prop
    have hmap := tv_map_le F hf P Q
    have hx : P.map F = (zlaw (Fin d)).map (fun z => qstat w (fun i => Real.sqrt (eig i)*z i)) := by
      change (multivariateGaussian 0 (diagonal eig)).map F = _
      rw [← gauss_diag_from_normals eig (fun i => (hpos i).le), Measure.map_map hf (by fun_prop)]
      rfl
    have hy : Q.map F = (zlaw (Fin d)).map (qstat w) := by
      change (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).map F = _
      rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, Measure.map_map hf (by fun_prop)]
      rfl
    rw [← hx, ← hy] at h
    linarith
  · have hn : D = 0 := le_antisymm (le_of_not_gt hD) (Real.sqrt_nonneg _)
    rw [hn]
    simp [tv_nonneg]

private lemma covariance_displacement_bound {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (hsmall : tvDist (multivariateGaussian u A) (multivariateGaussian v B) ≤ 1/600) :
    Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace ≤
      100 * tvDist (multivariateGaussian u A) (multivariateGaussian v B) := by
  obtain ⟨T,eig,hT,hpos,ha,hb⟩ := sim_congr A B hA hB
  have htrace := relative_trace_spectrum A B T eig hT ha hb
  let P := multivariateGaussian u A
  let Q := multivariateGaussian v B
  let tv := tvDist P Q
  have ht : 0 ≤ tv := tv_nonneg _ _
  change tv ≤ 1/600 at hsmall
  let diff (xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := (Real.sqrt 2)⁻¹ • (xy.1-xy.2)
  have hsym := tv_map_le diff (by dsimp [diff]; fun_prop) (P.prod P) (Q.prod Q)
  rw [show (P.prod P).map diff = multivariateGaussian 0 A from gauss_sample_difference _ _ hA,
      show (Q.prod Q).map diff = multivariateGaussian 0 B from gauss_sample_difference _ _ hB] at hsym
  have ht2 := hsym.trans (tv_prod_self_le P Q)
  let L := (Matrix.toEuclideanLin T⁻¹).toContinuousLinearMap
  have hlin := tv_map_le L L.continuous.measurable (multivariateGaussian 0 A) (multivariateGaussian 0 B)
  rw [MathlibGap.multivariateGaussian_map_toEuclideanLin _ hA.posSemidef T⁻¹,
    MathlibGap.multivariateGaussian_map_toEuclideanLin _ hB.posSemidef T⁻¹] at hlin
  have hTd := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have hTf : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul _ hTd
  have hTi : Tᴴ * T⁻¹ᵀ = 1 := by
    have h := congrArg Matrix.transpose hTf
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hA' : T⁻¹ * A * T⁻¹ᵀ = diagonal eig := by
    rw [ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTf, Matrix.one_mul, Matrix.mul_assoc, hTi, Matrix.mul_one]
  have hB' : T⁻¹ * B * T⁻¹ᵀ = 1 := by
    rw [hb, ← Matrix.mul_assoc, hTf, Matrix.one_mul, hTi]
  rw [hA',hB'] at hlin
  let m (i : Fin d) := max 1 (eig i)
  let rel (i : Fin d) := (eig i - 1)/m i
  let D := Real.sqrt (∑ i, rel i^2)
  have hD2 : D^2 = ∑ i, rel i^2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hs := relative_eig_tv eig hpos
  change min D 1 ≤ _ at hs
  have hr : min D 1 ≤ 60*tv := by
    change _ ≤ 2*tv at ht2
    linarith
  have hDlt : D < 1 := by
    by_contra! h
    rw [min_eq_right h] at hr
    linarith
  rw [min_eq_left hDlt.le] at hr
  have hDsm : D ≤ 1 / 10 := by linarith
  have hrel (i : Fin d) : |rel i| ≤ D := by
    have hh := Finset.single_le_sum (f := fun i => rel i^2) (fun j _ => sq_nonneg (rel j)) (Finset.mem_univ i)
    rw [← hD2] at hh
    exact (abs_le_of_sq_le_sq hh hD0)
  have hm1 (i : Fin d) : 1 ≤ m i := le_max_left ..
  have hm0 (i : Fin d) : 0 < m i := lt_of_lt_of_le zero_lt_one (hm1 i)
  have heq (i : Fin d) : rel i*m i = eig i-1 := div_mul_cancel₀ _ (hm0 i).ne'
  have hm (i : Fin d) : m i ≤ 10/9 := by
    unfold m
    apply max_le (by norm_num)
    by_cases hh : eig i ≤ 1
    · linarith
    · have hmi : m i = eig i := max_eq_right (le_of_not_ge hh)
      have hbound := (le_abs_self (rel i)).trans ((hrel i).trans hDsm)
      have hh' := mul_le_mul_of_nonneg_right hbound (hm0 i).le
      rw [heq i,hmi] at hh'
      linarith
  have hsum : ∑ i, (eig i - 1)^2 ≤ (10/9*D)^2 := by
    rw [mul_pow, hD2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← heq, mul_pow, mul_comm]
    gcongr
    exact hm i
  rw [htrace]
  refine (Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩).trans ?_
  change 10/9*D ≤ 100*tv
  linarith

open MarkovChainCLT MeasureTheory ProbabilityTheory
open scoped Matrix

theorem local_lower {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hsmall : tvDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≤ 1 / 600) :
    1 / 200 * max (Real.sqrt (S₂⁻¹ * (S₁ - S₂) * S₂⁻¹ * (S₁ - S₂)).trace)
        (Real.sqrt ((WithLp.ofLp μ₂ - WithLp.ofLp μ₁) ⬝ᵥ (S₂⁻¹ *ᵥ (WithLp.ofLp μ₂ - WithLp.ofLp μ₁)))) ≤
        tvDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)  := by
  have hcov := covariance_displacement_bound μ₁ μ₂ S₁ S₂ hS₁ hS₂ hsmall
  have hmean := mean_displacement_bound μ₁ μ₂ S₁ S₂ hS₁ hS₂ hsmall
  have ht := tv_nonneg (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)
  have h : max _ _ ≤ 200 * tvDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) :=
    max_le (hcov.trans (by linarith only [ht])) (hmean.trans (by linarith only [ht]))
  linarith only [h]
end GaussianRelativeLower

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix
namespace RelativeGaussian

/-- For positive real densities, the log-likelihood ratio is the pointwise difference of logs. -/
private theorem llr_eq_log_densities {X : Type*} [MeasurableSpace X]
    (P Q m : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite m]
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hpos : ∀ x, 0 < p x) (hqpos : ∀ x, 0 < q x)
    (hP : P = m.withDensity (fun x => ENNReal.ofReal (p x)))
    (hQ : Q = m.withDensity (fun x => ENNReal.ofReal (q x))) :
    P ≪ Q ∧ llr P Q =ᵐ[P] fun x => Real.log (p x) - Real.log (q x) := by
  have hPm : P ≪ m := hP ▸ withDensity_absolutelyContinuous _ _
  have hQm : Q ≪ m := hQ ▸ withDensity_absolutelyContinuous _ _
  have hmQ : m ≪ Q := by
    intro s hs
    rw [hQ, withDensity_apply_eq_zero hq.ennreal_ofReal] at hs
    have hfull : {x | ENNReal.ofReal (q x) ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall (fun x => ENNReal.ofReal_ne_zero_iff.mpr (hqpos x))
    simpa only [hfull, Set.univ_inter] using hs
  have hPQ : P ≪ Q := hPm.trans hmQ
  refine ⟨hPQ, ?_⟩
  have hpr : P.rnDeriv m =ᵐ[m] fun x => ENNReal.ofReal (p x) := by
    rw [hP]
    exact Measure.rnDeriv_withDensity _ hp.ennreal_ofReal
  have hqr : Q.rnDeriv m =ᵐ[m] fun x => ENNReal.ofReal (q x) := by
    rw [hQ]
    exact Measure.rnDeriv_withDensity _ hq.ennreal_ofReal
  filter_upwards [hPQ (Measure.rnDeriv_eq_div hPm hQm), hPm hpr, hPm hqr] with x hratio hp' hq'
  simp only [llr, hratio, hp', hq', ENNReal.toReal_div, ENNReal.toReal_ofReal (hpos x).le,
    ENNReal.toReal_ofReal (hqpos x).le, Real.log_div (hpos x).ne' (hqpos x).ne']

private def quad {d : Type} [Fintype d] (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp x)

private theorem quad_sum {d : Type} [Fintype d] (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    quad A x = ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


set_option backward.isDefEq.respectTransparency false in
private theorem shifted_moment {d : Type} [Fintype d] [DecidableEq d]
    (A S : Matrix d d ℝ) (hS : S.PosSemidef) (μ ν : EuclideanSpace ℝ d) :
    let P := multivariateGaussian μ S
    Integrable (fun x => quad A (x - ν)) P ∧
    (∫ x, quad A (x - ν) ∂P) = (A * S).trace + quad A (μ - ν) := by
  let P := multivariateGaussian μ S
  have hL (i : d) : MemLp (fun x : EuclideanSpace ℝ d => x i) 2 P := by
    change MemLp (fun x => EuclideanSpace.proj i x) 2 P
    exact ContinuousLinearMap.comp_memLp' _ IsGaussian.memLp_two_id
  have hm (i : d) : ∫ x : EuclideanSpace ℝ d, x i ∂P = μ i := by
    have h := (EuclideanSpace.proj i).integral_comp_id_comm (μ := P) IsGaussian.integrable_id
    simpa [P] using h
  have hme (i j : d) : ∫ x : EuclideanSpace ℝ d, x i * x j ∂P = S j i + μ i * μ j := by
    have h := covariance_eval_multivariateGaussian (μ := μ) hS i j
    rw [covariance_eq_sub (hL i) (hL j), hm, hm] at h
    have hs : S i j = S j i := by simpa using hS.isHermitian.apply j i
    simp only [Pi.mul_apply] at h
    linarith
  have hI (i : d) : Integrable (fun x : EuclideanSpace ℝ d => x i) P := (hL i).integrable (by norm_num)
  have hprod (i j : d) := (hL i).integrable_mul (hL j)
  have hshift (i j : d) : Integrable (fun x : EuclideanSpace ℝ d => A i j * ((x i - ν i) * (x j - ν j))) P :=
    (((hL i).sub (memLp_const _)).integrable_mul ((hL j).sub (memLp_const _))).const_mul _
  have hs (i j : d) : ∫ x : EuclideanSpace ℝ d, (x i - ν i) * (x j - ν j) ∂P =
      S j i + (μ i - ν i) * (μ j - ν j) := by
    have he (x : EuclideanSpace ℝ d) : (x i - ν i) * (x j - ν j) =
        (x i * x j - ν j * x i) - ν i * x j + ν i * ν j := by ring
    simp_rw [he]
    rw [integral_add (f := fun x : EuclideanSpace ℝ d => x i * x j - ν j * x i - ν i * x j) (g := fun _ => ν i * ν j) (((hprod i j).sub ((hI i).const_mul _)).sub ((hI j).const_mul _)) (integrable_const _),
      integral_sub (f := fun x : EuclideanSpace ℝ d => x i*x j - ν j*x i) (g := fun x => ν i*x j) ((hprod i j).sub ((hI i).const_mul _)) ((hI j).const_mul _),
      integral_sub (f := fun x : EuclideanSpace ℝ d => x i*x j) (g := fun x => ν j*x i) (hprod i j) ((hI i).const_mul _), integral_const_mul, integral_const_mul, hm, hm, hme]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have he (x : EuclideanSpace ℝ d) : quad A (x - ν) = ∑ i, ∑ j, A i j * ((x i-ν i)*(x j-ν j)) := quad_sum A _
  refine ⟨?_, ?_⟩
  · simp_rw [he]; exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hshift i j))
  · simp_rw [he]; rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hshift i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hshift _ j), integral_const_mul, hs, mul_add, Finset.sum_add_distrib]
    rfl

private noncomputable def normConst {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ) : ℝ :=
  1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card d * S.det)

private noncomputable def dens {d : Type} [Fintype d] [DecidableEq d] (μ : EuclideanSpace ℝ d) (S : Matrix d d ℝ)
    (x : EuclideanSpace ℝ d) : ℝ := normConst S * Real.exp (-(1/2) * quad S⁻¹ (x-μ))

private lemma nc_pos {d : Type} [Fintype d] [DecidableEq d] {S : Matrix d d ℝ} (hs : S.PosDef) : 0 < normConst S := by
  unfold normConst; have := hs.det_pos; positivity

private theorem log_normalizer {d : Type} [Fintype d] [DecidableEq d] {S T : Matrix d d ℝ}
    (hs : S.PosDef) (ht : T.PosDef) :
    Real.log (normConst S) - Real.log (normConst T) = (Real.log T.det - Real.log S.det) / 2 := by
  have hp : (0:ℝ) < (2 * Real.pi)^Fintype.card d := by positivity
  simp only [normConst, one_div, Real.log_inv, Real.log_sqrt (mul_pos hp hs.det_pos).le,
    Real.log_sqrt (mul_pos hp ht.det_pos).le, Real.log_mul hp.ne' hs.det_pos.ne', Real.log_mul hp.ne' ht.det_pos.ne']
  ring

noncomputable section

set_option backward.isDefEq.respectTransparency false in
theorem kl_gaussian {d : Type} [Fintype d] [DecidableEq d] (μ ν : EuclideanSpace ℝ d)
    (S T : Matrix d d ℝ) (hS : S.PosDef) (hT : T.PosDef) :
    klDiv (multivariateGaussian μ S) (multivariateGaussian ν T) =
      ENNReal.ofReal (((T⁻¹ * S).trace - Fintype.card d + Real.log T.det - Real.log S.det +
        (WithLp.ofLp (μ-ν) ⬝ᵥ (T⁻¹ *ᵥ WithLp.ofLp (μ-ν)))) / 2) := by
  let P := multivariateGaussian μ S
  let Q := multivariateGaussian ν T
  have hdens (m : EuclideanSpace ℝ d) (A : Matrix d d ℝ) (hA : A.PosDef) :
      multivariateGaussian m A = volume.withDensity (fun x => ENNReal.ofReal (dens m A x)) :=
    BosonicResources.multivariateGaussian_density m A hA
  have hmeas (m : EuclideanSpace ℝ d) (A : Matrix d d ℝ) : Measurable (dens m A) := by
    unfold dens; simp_rw [quad_sum]; fun_prop
  have hpos (m : EuclideanSpace ℝ d) (A : Matrix d d ℝ) (hA : A.PosDef) (x) : 0 < dens m A x :=
    mul_pos (nc_pos hA) (Real.exp_pos _)
  obtain ⟨hac, hr⟩ := llr_eq_log_densities P Q volume _ _ (hmeas _ _) (hmeas _ _) (hpos _ _ hS) (hpos _ _ hT)
    (hdens _ _ hS) (hdens _ _ hT)
  let c := (Real.log T.det - Real.log S.det) / 2
  have hratio : llr P Q =ᵐ[P] fun x => c + (1/2 : ℝ) * (quad T⁻¹ (x-ν) - quad S⁻¹ (x-μ)) := by
    filter_upwards [hr] with x hx
    rw [hx]; simp only [dens, Real.log_mul (nc_pos hS).ne' (Real.exp_pos _).ne',
      Real.log_mul (nc_pos hT).ne' (Real.exp_pos _).ne', Real.log_exp]
    have h := log_normalizer hS hT; dsimp [c]; linarith
  obtain ⟨hiT, heT⟩ := shifted_moment T⁻¹ S hS.posSemidef μ ν
  obtain ⟨hiS, heS⟩ := shifted_moment S⁻¹ S hS.posSemidef μ μ
  have hi := (hiT.sub hiS).const_mul (1/2 : ℝ)
  have hInt : Integrable (llr P Q) P := ((integrable_const c).add hi).congr hratio.symm
  change klDiv P Q = _
  rw [klDiv_of_ac_of_integrable hac hInt, integral_congr_ae hratio]
  change ENNReal.ofReal ((∫ x, c + (1/2 : ℝ) * (quad T⁻¹ (x-ν) - quad S⁻¹ (x-μ)) ∂P) + Q.real Set.univ - P.real Set.univ) = _
  rw [integral_add (f := fun _ => c) (g := fun x => (1/2:ℝ) * (quad T⁻¹ (x-ν) - quad S⁻¹ (x-μ))) (integrable_const _) hi, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub hiT hiS, heT, heS, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    Matrix.trace_one, probReal_univ]
  simp only [sub_self, quad, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, add_zero]
  congr 1; dsimp [c]; ring

end
end RelativeGaussian
open MeasureTheory ProbabilityTheory InformationTheory Matrix Finset
open scoped ENNReal Matrix MatrixOrder BigOperators
namespace RelativeGaussian
/-- Simultaneous diagonalization of two positive definite real quadratic forms by congruence. -/
private lemma sim_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (T : Matrix ι ι ℝ) (eig : ι → ℝ), IsUnit T ∧ (∀ i, 0 < eig i) ∧
      A = T * diagonal eig * Tᴴ ∧ B = T * Tᴴ := by
  let W := CFC.sqrt B
  have hW : W.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt B hB.isStrictlyPositive)
  have hW2 : W * W = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  let H := W⁻¹ * A * W⁻¹
  have hH : H.PosDef := by
    have h := hA.conjTranspose_mul_mul_same (B := W⁻¹)
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hW.isUnit))
    simpa only [hW.inv.isHermitian.eq] using h
  let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
  have hU : IsUnit U := Unitary.isUnit_coe
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hs : H = U * diagonal hH.isHermitian.eigenvalues * Uᴴ := by
    have spec := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at spec
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using spec
  refine ⟨W * U, hH.isHermitian.eigenvalues, hW.isUnit.mul hU, hH.eigenvalues_pos, ?_, ?_⟩
  · calc A = W * H * W := by
           dsimp [H]
           rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc W, Matrix.mul_nonsing_inv W hWd, Matrix.one_mul,
             Matrix.nonsing_inv_mul_cancel_right _ _ hWd]
         _ = _ := by
           conv_lhs => rw [hs]
           rw [Matrix.conjTranspose_mul, hW.isHermitian.eq]
           simp only [Matrix.mul_assoc]
  · rw [← hW2, Matrix.conjTranspose_mul, hW.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU2, Matrix.one_mul]

private lemma relative_spectrum {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B T : Matrix ι ι ℝ) (eig : ι → ℝ) (hT : IsUnit T)
    (hA : A = T * diagonal eig * Tᴴ) (hB : B = T * Tᴴ) :
    (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace = ∑ i, (eig i - 1)^2 ∧
      (A+B).det = B.det * ∏ i, (eig i + 1) ∧ A.det = B.det * ∏ i, eig i ∧
      ∀ k : ℝ, (∀ i, 0 ≤ k * (eig i + 1) - 1) → (k • (A+B) - B).PosSemidef := by
  have hTd := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hT'd := (Matrix.isUnit_iff_isUnit_det Tᴴ).mp (by simpa using hT)
  have hplus : A+B = T * diagonal (fun i => eig i + 1) * Tᴴ := by
    rw [hA, hB, ← Matrix.diagonal_add, Matrix.diagonal_one, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
  have hminus : A-B = T * diagonal (fun i => eig i - 1) * Tᴴ := by
    rw [hA, hB, ← Matrix.diagonal_sub, Matrix.diagonal_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hrel : B⁻¹ * (A-B) = (Tᴴ)⁻¹ * diagonal (fun i => eig i - 1) * Tᴴ := by
    rw [hminus, hB, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hTd]
  constructor
  · rw [Matrix.mul_assoc (B⁻¹ * (A-B)), hrel]
    let D := diagonal (fun i => eig i - 1)
    change ((Tᴴ)⁻¹ * D * Tᴴ * ((Tᴴ)⁻¹ * D * Tᴴ)).trace = _
    have h : (Tᴴ)⁻¹ * D * Tᴴ * ((Tᴴ)⁻¹ * D * Tᴴ) = (Tᴴ)⁻¹ * (D * D) * Tᴴ := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT'd]
    rw [h, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hT'd, Matrix.one_mul]
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]
  constructor
  · rw [hplus, hB, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  constructor
  · rw [hA, hB, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  · intro k hk
    have H := (Matrix.posSemidef_diagonal_iff.mpr hk).mul_mul_conjTranspose_same T
    have eqd : diagonal (fun i => k * (eig i + 1) - 1) =
        k • diagonal (fun i => eig i + 1) - (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [hij]
    rw [eqd, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul] at H
    rw [hplus, hB]
    exact H


private lemma log_quad_bound (x : ℝ) (hx : 1/2 ≤ x) : x - 1 - Real.log x ≤ (x - 1)^2 := by
  let f (y : ℝ) := Real.log y - y + 1 + (y-1)^2
  let df (y : ℝ) := (y-1)*(2*y-1)/y
  have deriv_f (y : ℝ) (hy : 0 < y) : HasDerivAt f (df y) y := by
    have H := (((Real.hasDerivAt_log hy.ne').sub (hasDerivAt_id y)).add_const 1).add (((hasDerivAt_id y).sub_const 1).pow 2)
    convert H using 1
    all_goals first | rfl | (simp [df, id]; field_simp [hy.ne']; ring)
  have h0 (y : ℝ) (hy : 0 < y) : ContinuousAt f y := (deriv_f y hy).continuousAt
  have goal : f 1 ≤ f x := by
    by_cases hh : 1 ≤ x
    · apply (monotoneOn_of_hasDerivWithinAt_nonneg (f' := df) (convex_Ici (1:ℝ)) _ _ _) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh
      · intro y hy; exact (h0 y (by linarith [Set.mem_Ici.mp hy])).continuousWithinAt
      · intro y hy; exact (deriv_f y (by linarith [Set.mem_Ici.mp (interior_subset hy)])).hasDerivWithinAt
      · intro y hy; have h := Set.mem_Ici.mp (interior_subset hy); dsimp [df]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    · have hz := le_of_not_ge hh
      apply (antitoneOn_of_hasDerivWithinAt_nonpos (f' := df) (convex_Icc (1/2:ℝ) 1) _ _ _) (Set.mem_Icc.mpr ⟨hx,hz⟩) (Set.mem_Icc.mpr ⟨by norm_num,le_rfl⟩) hz
      · intro y hy; exact (h0 y (by linarith [hy.1])).continuousWithinAt
      · intro y hy; exact (deriv_f y (by linarith [(interior_subset hy).1])).hasDerivWithinAt
      · intro y hy; have h := Set.mem_Icc.mp (interior_subset hy); dsimp [df]; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [h.2]) (by linarith [h.1])) (by linarith [h.1])
  simp [f] at goal; linarith

private theorem trace_log_bound {d : Type} [Fintype d] [DecidableEq d]
    (S T : Matrix d d ℝ) (hS : S.PosDef) (hT : T.PosDef)
    (hsmall : Real.sqrt (T⁻¹ * (S-T) * T⁻¹ * (S-T)).trace ≤ 1/2) :
    (T⁻¹*S).trace - Fintype.card d + Real.log T.det - Real.log S.det ≤
       (T⁻¹*(S-T)*T⁻¹*(S-T)).trace := by
  obtain ⟨W,e,hW,he,hs,ht⟩ := sim_congr S T hS hT
  obtain ⟨htr, -, hd, -⟩ := relative_spectrum S T W e hW hs ht
  have hl (i : d) : 1/2 ≤ e i := by
    rw [htr] at hsmall
    have hh := Finset.single_le_sum (s := Finset.univ) (f := fun i : d => (e i-1)^2) (by intros; positivity) (Finset.mem_univ i)
    nlinarith [Real.sq_sqrt (x := ∑ i, (e i-1)^2) (by positivity), Real.sqrt_nonneg (∑ i, (e i-1)^2)]
  have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have hW'd := (Matrix.isUnit_iff_isUnit_det Wᴴ).mp (by simpa using hW)
  have ts : (T⁻¹*S).trace = ∑ i, e i := by
    rw [ht,hs,Matrix.mul_inv_rev]
    have eqm : (Wᴴ)⁻¹ * W⁻¹ * (W * diagonal e * Wᴴ) = (Wᴴ)⁻¹ * diagonal e * Wᴴ := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hWd]
    rw [eqm, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hW'd, Matrix.one_mul, Matrix.trace_diagonal]
  rw [ts, hd, Real.log_mul hT.det_pos.ne' (Finset.prod_pos (fun i _ => he i)).ne', Real.log_prod (fun i _ => (he i).ne'), htr]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => log_quad_bound (e i) (hl i))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith

open MarkovChainCLT

/-- The upper half of the sharp local total variation comparison. -/
theorem local_tv_upper {d : ℕ} (μ ν : EuclideanSpace ℝ (Fin d)) (S T : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (hT : T.PosDef)
    (htv : tvDist (multivariateGaussian μ S) (multivariateGaussian ν T) ≤ 1/600) :
    tvDist (multivariateGaussian μ S) (multivariateGaussian ν T) ≤
      1 / Real.sqrt 2 * max (Real.sqrt (T⁻¹*(S-T)*T⁻¹*(S-T)).trace)
        (Real.sqrt ((WithLp.ofLp ν - WithLp.ofLp μ) ⬝ᵥ (T⁻¹ *ᵥ (WithLp.ofLp ν - WithLp.ofLp μ)))) := by
  let u := WithLp.ofLp ν - WithLp.ofLp μ
  let F := (T⁻¹*(S-T)*T⁻¹*(S-T)).trace
  let G := u ⬝ᵥ (T⁻¹ *ᵥ u)
  let Δ := max (Real.sqrt F) (Real.sqrt G)
  change _ ≤ 1 / Real.sqrt 2 * Δ
  have d0 : 0 ≤ Δ := (Real.sqrt_nonneg F).trans (le_max_left _ _)
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h2p : 0 < Real.sqrt 2 := by positivity
  by_cases hbig : 1/600 ≤ 1 / Real.sqrt 2 * Δ
  · exact htv.trans hbig
  have δsmall : Δ ≤ 1/2 := by
    have hh : Δ / Real.sqrt 2 < 1/600 := by simpa [div_eq_mul_inv, mul_comm] using lt_of_not_ge hbig
    have hs := (div_lt_iff₀ h2p).mp hh
    nlinarith
  have hk := trace_log_bound S T hS hT ((le_max_left _ _).trans δsmall)
  have hsign : WithLp.ofLp (μ-ν) = -u := by dsimp [u]; change WithLp.ofLp μ - WithLp.ofLp ν = -(_-_); abel
  have hkl := kl_gaussian μ ν S T hS hT
  rw [hsign, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] at hkl
  let P := multivariateGaussian μ S
  let Q := multivariateGaussian ν T
  have hkle : klDiv P Q ≤ ENNReal.ofReal (Δ ^ 2) := by
    rw [show klDiv P Q = _ from hkl]
    apply ENNReal.ofReal_le_ofReal
    have hf : F ≤ Δ ^2 := (Real.sqrt_le_left d0).mp (le_max_left _ _)
    have hg : G ≤ Δ ^2 := (Real.sqrt_le_left d0).mp (le_max_right _ _)
    change (T⁻¹ * S).trace - ↑(Fintype.card (Fin d)) + Real.log T.det - Real.log S.det ≤ F at hk
    change ((T⁻¹ * S).trace - ↑(Fintype.card (Fin d)) + Real.log T.det - Real.log S.det + G)/2 ≤ Δ^2
    linarith
  have hfin : klDiv P Q ≠ ⊤ := (lt_of_le_of_lt hkle ENNReal.ofReal_lt_top).ne
  have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkle).trans_eq (ENNReal.toReal_ofReal (sq_nonneg Δ))
  unfold tvDist
  refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ ?_
  rintro _ ⟨B, hB, rfl⟩
  change |P.real B - Q.real B| ≤ _
  have hb := BanditAlgorithm.pinsker_squared_event_difference P Q hB hfin
  have habs := sq_abs (P.real B - Q.real B)
  have hs : (Real.sqrt 2 * |P.real B - Q.real B|)^2 ≤ Δ^2 := by
    rw [mul_pow, h2, habs]; nlinarith
  have := (sq_le_sq₀ (mul_nonneg h2p.le (abs_nonneg _)) d0).mp hs
  rw [one_div_mul_eq_div]; exact (le_div_iff₀ h2p).mpr (by linarith)

end RelativeGaussian
open MarkovChainCLT
theorem solution {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hsmall : tvDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≤ 1 / 600) :
    1 / 200 * max (Real.sqrt (S₂⁻¹ * (S₁ - S₂) * S₂⁻¹ * (S₁ - S₂)).trace)
        (Real.sqrt ((WithLp.ofLp μ₂ - WithLp.ofLp μ₁) ⬝ᵥ (S₂⁻¹ *ᵥ (WithLp.ofLp μ₂ - WithLp.ofLp μ₁)))) ≤
        tvDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ∧
      tvDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≤
        1 / Real.sqrt 2 * max (Real.sqrt (S₂⁻¹ * (S₁ - S₂) * S₂⁻¹ * (S₁ - S₂)).trace)
          (Real.sqrt ((WithLp.ofLp μ₂ - WithLp.ofLp μ₁) ⬝ᵥ
            (S₂⁻¹ *ᵥ (WithLp.ofLp μ₂ - WithLp.ofLp μ₁)))) :=
  ⟨GaussianRelativeLower.local_lower μ₁ μ₂ S₁ S₂ hS₁ hS₂ hsmall,
    RelativeGaussian.local_tv_upper μ₁ μ₂ S₁ S₂ hS₁ hS₂ hsmall⟩
