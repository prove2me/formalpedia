-- Prove2me | solution 1 for BQPNotInIP.OracleSep.theorem_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:20:11.870402+00:00
-- url     : https://prove2.me/submissions/5848d553-2710-44fe-8eaf-3f94efe3ccf5

import Theorems.hex_e1.hex_9d.Thm_BQPNotInIP_OracleSep_lemma_6_3
import Theorems.hex_17.hex_24.Thm_BQPNotInIP_OracleSep_lemma_6_5

open MeasureTheory ProbabilityTheory
set_option autoImplicit false

namespace BQPNotInIP.OracleSep.H64

open BQPNotInIP.OracleSep

lemma measurable_sign' : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    funext r; rfl
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma measurable_signs {m : ℕ} : Measurable (signs : RVec m → RVec m) :=
  measurable_pi_lambda _ fun i => measurable_sign'.comp (measurable_pi_apply i)

lemma abs_sign_le (t : ℝ) : |Real.sign t| ≤ 1 := by
  unfold Real.sign; split_ifs <;> norm_num

lemma signs_mem_cube {m : ℕ} (x : RVec m) : signs x ∈ cube m := fun i => abs_sign_le _

lemma cube_eq {m : ℕ} : cube m = Set.univ.pi fun _ : Fin m => Set.Icc (-1:ℝ) 1 := by
  ext x; simp only [cube, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]

lemma isCompact_cube {m : ℕ} : IsCompact (cube m) := by
  rw [cube_eq]; exact isCompact_univ_pi fun _ => isCompact_Icc

lemma convex_cube {m : ℕ} : Convex ℝ (cube m) := by
  rw [cube_eq]; exact convex_pi fun _ _ => convex_Icc _ _

lemma bound_on_cube {m : ℕ} (F : RVec m → ℝ) (hF : Continuous F) :
    ∃ C : ℝ, ∀ x ∈ cube m, |F x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_cube.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩

/-- `F ∘ signs ∘ g` is integrable for every probability measure and measurable `g`. -/
lemma integrable_F_signs {m : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (F : RVec m → ℝ) (hF : Continuous F) {g : α → RVec m}
    (hg : Measurable g) : Integrable (fun z => F (signs (g z))) μ := by
  obtain ⟨C, hC⟩ := bound_on_cube F hF
  refine Integrable.of_bound ?_ C (Filter.Eventually.of_forall fun z => ?_)
  · exact (hF.measurable.comp (measurable_signs.comp hg)).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using hC _ (signs_mem_cube _)

lemma fderiv_norm_le {m : ℕ} (F : RVec m → ℝ) (x : RVec m) :
    ‖fderiv ℝ F x‖ ≤ gradientL1 F x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _) ?_
  intro v
  have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : RVec m) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, Real.norm_eq_abs]
  calc |∑ i, v i * (fderiv ℝ F x) (Pi.single i 1)|
      ≤ ∑ i, |v i * (fderiv ℝ F x) (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖∑ j, v j • (Pi.single j (1:ℝ) : RVec m)‖ * |coordDeriv F i x| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, ← hv]
        exact mul_le_mul_of_nonneg_right (by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (abs_nonneg _)
    _ = gradientL1 F x * ‖∑ j, v j • (Pi.single j (1:ℝ) : RVec m)‖ := by
        rw [gradientL1, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma L_nonneg {m : ℕ} (F : RVec m → ℝ) (L : ℝ)
    (hgrad : ∀ x ∈ cube m, gradientL1 F x ≤ L) : 0 ≤ L :=
  le_trans (Finset.sum_nonneg fun i _ => abs_nonneg _)
    (hgrad 0 (fun i => by simp))

lemma F_sub_le {m : ℕ} (F : RVec m → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (L : ℝ)
    (hgrad : ∀ x ∈ cube m, gradientL1 F x ≤ L) {u v : RVec m}
    (hu : u ∈ cube m) (hv : v ∈ cube m) : |F u - F v| ≤ 2 * L := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have h := convex_cube.norm_image_sub_le_of_norm_fderiv_le (f := F) (C := L)
    (fun x _ => hd x) (fun x hx => (fderiv_norm_le F x).trans (hgrad x hx)) hv hu
  have hn : ‖u - v‖ ≤ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    have h1 := hu i; have h2 := hv i
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hL := L_nonneg F L hgrad
  rw [Real.norm_eq_abs] at h
  nlinarith

/-- Coordinate law of `gaussian`. -/
lemma gaussian_coord {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (i : Fin m) :
    (gaussian m cov).map (fun x => x i) = gaussianReal 0 (cov i i).toNNReal := by
  unfold gaussian
  rw [Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  have := (measurePreserving_eval_multivariateGaussian (μ := 0) hcov (i := i)).map_eq
  convert this using 2 <;> first | rfl | simp

instance {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) : IsProbabilityMeasure (gaussian m cov) := by
  unfold gaussian
  exact Measure.isProbabilityMeasure_map (by fun_prop)

instance {m : ℕ} (c1 c2 : Matrix (Fin m) (Fin m) ℝ) :
    IsProbabilityMeasure (gaussianPair c1 c2) := by
  unfold gaussianPair; infer_instance

lemma gaussianReal_comb (α β : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => α * p.1 + β * p.2) =
      gaussianReal 0 (NNReal.mk (α^2) (sq_nonneg α) * 1 + NNReal.mk (β^2) (sq_nonneg β) * 1) := by
  have h1 : (fun p : ℝ × ℝ => α * p.1 + β * p.2) =
      (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (α * ·) (β * ·) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero]
  have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
    (v₁ := NNReal.mk (α^2) (sq_nonneg α) * 1) (v₂ := NNReal.mk (β^2) (sq_nonneg β) * 1)
  rw [add_zero] at this
  exact this

/-- Law of a coordinate of an interpolation under `gaussianPair 1 cov`. -/
lemma interp_coord_law {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (τ : ℝ) (hτ : 0 ≤ τ ∧ τ ≤ 1) (i : Fin m) :
    (gaussianPair 1 cov).map (fun z => interpolate τ z i) = gaussianReal 0 1 := by
  have hpair : (gaussianPair 1 cov).map (fun z : RVec m × RVec m => (z.1 i, z.2 i)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    unfold gaussianPair
    rw [show (fun z : RVec m × RVec m => (z.1 i, z.2 i)) = Prod.map (fun x => x i) (fun x => x i)
      from rfl, ← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i),
      gaussian_coord _ Matrix.PosSemidef.one, gaussian_coord _ hcov, hdiag]
    simp
  have h2 : (fun z : RVec m × RVec m => interpolate τ z i) =
      (fun p : ℝ × ℝ => Real.sqrt τ * p.1 + Real.sqrt (1 - τ) * p.2) ∘
        (fun z : RVec m × RVec m => (z.1 i, z.2 i)) := by
    funext z; simp [interpolate]
  rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), hpair, gaussianReal_comb]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one]
  rw [Real.sq_sqrt hτ.1, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - τ)]
  ring

lemma interpolate_measurable {m : ℕ} (τ : ℝ) :
    Measurable (fun z : RVec m × RVec m => interpolate τ z) := by
  unfold interpolate; fun_prop

/-- Standard Gaussian upper tail. -/
lemma gauss_tail_ge (c : ℝ) (hc : 0 ≤ c) :
    (gaussianReal 0 1).real {x | c ≤ x} ≤ Real.exp (-c^2/2) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := c) c hc
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c)
  rw [mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1) (by simp)] at h
  simp only [id] at h
  calc _ ≤ _ := h
    _ = Real.exp (-c^2/2) := by rw [← Real.exp_add]; congr 1; push_cast; ring

lemma gauss_tail_le (c : ℝ) (hc : 0 ≤ c) :
    (gaussianReal 0 1).real {x | x ≤ -c} ≤ Real.exp (-c^2/2) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x => -x) (t := c) c hc
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c))
  rw [mgf_gaussianReal (p := gaussianReal 0 1) (X := fun x => -x) (μ := 0) (v := 1)
    (by simpa using gaussianReal_map_neg (μ := (0:ℝ)) (v := 1))] at h
  have hs : {x : ℝ | c ≤ -x} = {x | x ≤ -c} := by ext x; simp; constructor <;> intro h <;> linarith
  rw [hs] at h
  calc _ ≤ _ := h
    _ = Real.exp (-c^2/2) := by rw [← Real.exp_add]; congr 1; push_cast; ring

lemma sign_clamp_eq (x g c : ℝ) (hg : |g| < c) :
    Real.sign (x + g) = Real.sign (max (-c) (min x c) + g) := by
  have hc : 0 < c := lt_of_le_of_lt (abs_nonneg g) hg
  rw [abs_lt] at hg
  rcases le_or_gt x c with h1 | h1
  · rcases le_or_gt (-c) x with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2]
    · rw [min_eq_left h1, max_eq_left (by linarith)]
      rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]
  · rw [min_eq_right h1.le, max_eq_right (by linarith)]
    rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]

/-- Clamping the shift changes `F ∘ signs` only on the tail event. -/
lemma clamp_flip {m : ℕ} (F : RVec m → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (L : ℝ)
    (hgrad : ∀ x ∈ cube m, gradientL1 F x ≤ L) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Ω → RVec m) (hG : Measurable G)
    (hlaw : ∀ i, μ.map (fun ω => G ω i) = gaussianReal 0 1) (a : RVec m) (c : ℝ) (hc : 0 ≤ c) :
    |(∫ ω, F (signs (a + G ω)) ∂μ) - (∫ ω, F (signs ((fun i => max (-c) (min (a i) c)) + G ω)) ∂μ)|
      ≤ 2 * L * (m * (2 * Real.exp (-c^2/2))) := by
  have hFc : Continuous F := hF.continuous
  set a' : RVec m := fun i => max (-c) (min (a i) c)
  set B : Fin m → Set Ω := fun i => {ω | c ≤ G ω i} ∪ {ω | G ω i ≤ -c}
  set U : Set Ω := ⋃ i ∈ (Finset.univ : Finset (Fin m)), B i
  have hGi : ∀ i, Measurable (fun ω => G ω i) := fun i => (measurable_pi_apply i).comp hG
  have hBm : ∀ i, MeasurableSet (B i) := fun i =>
    (measurableSet_le measurable_const (hGi i)).union (measurableSet_le (hGi i) measurable_const)
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun i _ => hBm i
  have hL : 0 ≤ L := L_nonneg F L hgrad
  have hI1 := integrable_F_signs μ F hFc (g := fun ω => a + G ω) (by fun_prop)
  have hI2 := integrable_F_signs μ F hFc (g := fun ω => a' + G ω) (by fun_prop)
  rw [← integral_sub hI1 hI2]
  have hpt : ∀ ω, ‖F (signs (a + G ω)) - F (signs (a' + G ω))‖ ≤
      U.indicator (fun _ => 2 * L) ω := by
    intro ω
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ U
    · rw [Set.indicator_of_mem hω]
      exact F_sub_le F hF L hgrad (signs_mem_cube _) (signs_mem_cube _)
    · rw [Set.indicator_of_notMem hω]
      have heq : signs (a + G ω) = signs (a' + G ω) := by
        funext i
        have hi : ω ∉ B i := fun h => hω (Set.mem_biUnion (Finset.mem_univ i) h)
        simp only [B, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hi
        exact sign_clamp_eq (a i) (G ω i) c (abs_lt.2 ⟨by linarith [hi.2], hi.1⟩)
      rw [heq, sub_self, abs_zero]
  have h1 := norm_integral_le_of_norm_le ((integrable_const (μ := μ) (2 * L)).indicator hUm)
    (Filter.Eventually.of_forall hpt)
  rw [integral_indicator_const _ hUm, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hB : ∀ i, μ.real (B i) ≤ 2 * Real.exp (-c^2/2) := by
    intro i
    refine (measureReal_union_le _ _).trans ?_
    have e1 : μ.real {ω | c ≤ G ω i} = (gaussianReal 0 1).real {x | c ≤ x} := by
      rw [← hlaw i]
      exact (map_measureReal_apply (hGi i) (measurableSet_Ici : MeasurableSet {x : ℝ | c ≤ x})).symm
    have e2 : μ.real {ω | G ω i ≤ -c} = (gaussianReal 0 1).real {x | x ≤ -c} := by
      rw [← hlaw i]
      exact (map_measureReal_apply (hGi i) (measurableSet_Iic : MeasurableSet {x : ℝ | x ≤ -c})).symm
    rw [e1, e2]; linarith [gauss_tail_ge c hc, gauss_tail_le c hc]
  calc μ.real U ≤ ∑ i, μ.real (B i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin m, 2 * Real.exp (-c^2/2) := Finset.sum_le_sum fun i _ => hB i
    _ = m * (2 * Real.exp (-c^2/2)) := by simp

lemma interpolate_one {m : ℕ} (z : RVec m × RVec m) : interpolate 1 z = z.1 := by
  simp [interpolate]

lemma exp_c {m : ℕ} (hm : 0 < m) :
    Real.exp (-(10 * Real.sqrt (Real.log (2*m)))^2/2) = 1 / (2*(m:ℝ))^50 := by
  have hpos : (0:ℝ) < 2*m := by positivity
  have hlog : 0 ≤ Real.log (2*m) := Real.log_nonneg (by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  have : -(10 * Real.sqrt (Real.log (2*m)))^2/2 = -((50:ℕ) * Real.log (2*m)) := by
    rw [mul_pow, Real.sq_sqrt hlog]; push_cast; ring
  rw [this, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos, one_div]

lemma flip_numeric {m : ℕ} (hm : 0 < m) (L : ℝ) (hL0 : 0 ≤ L) (hL : L ≤ m) :
    2 * L * (m * (2 * (1 / (2*(m:ℝ))^50))) ≤ 2 / (m:ℝ)^48 := by
  have hM : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0:ℝ) < m := by linarith
  have h2 : (2*(m:ℝ))^50 = 2^50 * (m:ℝ)^48 * (m:ℝ)^2 := by ring
  rw [h2]
  have hp : (0:ℝ) < (m:ℝ)^48 := by positivity
  have : 2 * L * (m * (2 * (1 / (2 ^ 50 * (m:ℝ) ^ 48 * (m:ℝ) ^ 2)))) =
      4 * L / (2^50 * (m:ℝ)^48 * m) := by field_simp; ring
  rw [this, div_le_div_iff₀ (by positivity) hp]
  have : 4 * L * (m:ℝ)^48 ≤ 4 * m * (m:ℝ)^48 := by nlinarith
  nlinarith [pow_pos hM0 48]

end BQPNotInIP.OracleSep.H64

open BQPNotInIP.OracleSep BQPNotInIP.OracleSep.H64 MeasureTheory ProbabilityTheory

theorem solution {m : ℕ} (hm : 0 < m) (F : RVec m → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : ConvexOn ℝ Set.univ F)
    (L K : ℝ) (hgrad : ∀ x ∈ cube m, gradientL1 F x ≤ L)
    (hhess : ∀ x ∈ cube m, hessianL1 F x ≤ K) (hL : L ≤ m)
    (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (β : ℝ) (hβ : 0 ≤ β)
    (hoff : ∀ i j, i ≠ j → |cov i j| ≤ β)
    (a : RVec m) (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) :
    |(∫ z, F (signs (a + interpolate ((1:ℝ)/2) z)) ∂(gaussianPair 1 cov)) -
      (∫ z, F (signs (a + z.1)) ∂(gaussianPair 1 cov))|
      ≤ comparisonError m L K β δ := by
  have hL0 : 0 ≤ L := L_nonneg F L hgrad
  have hM : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log (2*m) := Real.log_nonneg (by linarith)
  set s := Real.sqrt (Real.log (2*m)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set c := 10 * s with hcdef
  have hc0 : 0 ≤ c := by positivity
  set a' : RVec m := fun i => max (-c) (min (a i) c)
  have ha' : ‖a'‖ ≤ c := by
    refine (pi_norm_le_iff_of_nonneg hc0).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hz1 : (∫ z, F (signs (a + z.1)) ∂(gaussianPair 1 cov)) =
      ∫ z, F (signs (a + interpolate 1 z)) ∂(gaussianPair 1 cov) := by
    simp only [interpolate_one]
  rw [hz1]
  -- flips
  have hflip : ∀ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 →
      |(∫ z, F (signs (a + interpolate τ z)) ∂(gaussianPair 1 cov)) -
        (∫ z, F (signs (a' + interpolate τ z)) ∂(gaussianPair 1 cov))| ≤ 2 / (m:ℝ)^48 := by
    intro τ hτ
    have := clamp_flip F hF L hgrad (gaussianPair 1 cov) (fun z => interpolate τ z)
      (interpolate_measurable τ) (fun i => interp_coord_law cov hcov hdiag τ hτ i) a c hc0
    rw [hcdef, hs, exp_c hm] at this
    exact this.trans (flip_numeric hm L hL0 hL)
  have f1 := hflip (1/2) ⟨by norm_num, by norm_num⟩
  have f2 := hflip 1 ⟨by norm_num, le_refl _⟩
  obtain ⟨e1l, e1u⟩ := lemma_6_3 hm F hF hc L hgrad cov hcov hdiag a' ((1:ℝ)/2) δ
    ⟨le_refl _, by norm_num⟩ hδ
  obtain ⟨e2l, e2u⟩ := lemma_6_3 hm F hF hc L hgrad cov hcov hdiag a' 1 δ
    ⟨by norm_num, le_refl _⟩ hδ
  have h65 := lemma_6_5 hm F hF hc L K hgrad hhess hL cov hcov hdiag β hβ hoff a' δ hδ
  have hB : 18*L*δ*(‖a'‖ + s) ≤ 400*L*δ*s := by
    have : ‖a'‖ + s ≤ 11 * s := by linarith
    have hLd : 0 ≤ 18*L*δ := by have := hδ.1; positivity
    nlinarith
  rw [← hs] at e1u e2u
  unfold comparisonError
  rw [← hs]
  rw [abs_le] at f1 f2 h65 ⊢
  have hm48 : (2:ℝ) / (m:ℝ)^48 + 2 / (m:ℝ)^48 = 4 / (m:ℝ)^48 := by ring
  constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, h65.1, h65.2]
