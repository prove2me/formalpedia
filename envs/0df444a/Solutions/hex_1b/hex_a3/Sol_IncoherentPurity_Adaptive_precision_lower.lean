-- Prove2me | solution 1 for IncoherentPurity.Adaptive.precision_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:40:42.940499+00:00
-- url     : https://prove2.me/submissions/807336f5-0eea-4dda-a066-0b265a4c79d0

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_cb.hex_d0.Thm_IncoherentPurity_Adaptive_gaussian_testing
import Theorems.hex_fe.hex_b3.Thm_IncoherentPurity_Adaptive_povm_simulation
import Theorems.hex_92.hex_e7.Thm_IncoherentPurity_Adaptive_encoding_validity
import Theorems.hex_e5.hex_7b.Thm_IncoherentPurity_Adaptive_encoding_separation

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

namespace AuxPL

/-! ## Existence of an encoding (orthonormal basis of traceless Hermitian matrices) -/


abbrev Herm (d : ℕ) : Submodule ℝ (Op d) := selfAdjoint.submodule ℝ (Op d)

def trRe (d : ℕ) : Herm d →ₗ[ℝ] ℝ where
  toFun A := ((A : Op d).trace).re
  map_add' := by intro A B; simp [Matrix.trace_add]
  map_smul' := by intro r A; simp [Matrix.trace_smul]

def TL (d : ℕ) : Submodule ℝ (Herm d) := LinearMap.ker (trRe d)

def Space (d : ℕ) : Type := TL d

instance (d : ℕ) : AddCommGroup (Space d) := inferInstanceAs (AddCommGroup (TL d))
instance (d : ℕ) : Module ℝ (Space d) := inferInstanceAs (Module ℝ (TL d))

def toOp (d : ℕ) : Space d →ₗ[ℝ] Op d :=
  (Herm d).subtype ∘ₗ (TL d).subtype

def toTL {d : ℕ} (x : Space d) : TL d := x

lemma toOp_herm {d : ℕ} (x : Space d) : (toOp d x).IsHermitian :=
  ((toTL x : TL d) : Herm d).2

lemma toOp_trace {d : ℕ} (x : Space d) : (toOp d x).trace = 0 := by
  have h1 : ((toOp d x).trace).re = 0 := (toTL x).2
  have h2 : ((toOp d x).trace).im = 0 := by
    have := (toOp_herm x)
    have h3 : star (toOp d x).trace = (toOp d x).trace := by
      rw [← Matrix.trace_conjTranspose, this.eq]
    have := congrArg Complex.im h3
    simp at this
    linarith
  exact Complex.ext h1 h2

lemma toOp_injective (d : ℕ) : Function.Injective (toOp d) := by
  intro x y h
  have : ((toTL x : TL d) : Herm d) = ((toTL y : TL d) : Herm d) := Subtype.ext h
  exact Subtype.ext this

@[instance_reducible] def core (d : ℕ) : InnerProductSpace.Core ℝ (Space d) where
  inner x y := (toOp d x * toOp d y).trace.re
  conj_inner_symm x y := by
    simp only [conj_trivial]
    rw [Matrix.trace_mul_comm]
  re_inner_nonneg x := by
    have h := (toOp_herm x)
    have : 0 ≤ ((toOp d x)ᴴ * toOp d x).trace :=
      (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
    rw [h.eq] at this
    simpa using (Complex.nonneg_iff.mp this).1
  add_left x y z := by
    simp [add_mul, Matrix.trace_add]
  smul_left x y r := by
    simp [Matrix.trace_smul]
  definite x hx := by
    have h := (toOp_herm x)
    have hnn : 0 ≤ ((toOp d x)ᴴ * toOp d x).trace :=
      (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
    have hz : ((toOp d x)ᴴ * toOp d x).trace = 0 := by
      rw [h.eq] at hnn ⊢
      exact Complex.ext hx (Complex.nonneg_iff.mp hnn).2.symm
    rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hz
    apply toOp_injective d
    simpa using hz

instance (d : ℕ) : NormedAddCommGroup (Space d) := (core d).toNormedAddCommGroup
instance (d : ℕ) : InnerProductSpace ℝ (Space d) := InnerProductSpace.ofCore (core d).toCore

instance (d : ℕ) : FiniteDimensional ℝ (Space d) := inferInstanceAs (FiniteDimensional ℝ (TL d))

lemma inner_def {d : ℕ} (x y : Space d) :
    inner ℝ x y = (toOp d x * toOp d y).trace.re := rfl

/-- `i • ·` : skew-adjoint ≃ self-adjoint matrices. -/
def skewEquiv (d : ℕ) : skewAdjoint.submodule ℝ (Op d) ≃ₗ[ℝ] Herm d where
  toFun x := ⟨Complex.I • (x : Op d), by
    have hx : star (x : Op d) = -(x : Op d) := x.2
    change star (Complex.I • (x : Op d)) = Complex.I • (x : Op d)
    rw [star_smul, hx]; simp⟩
  invFun y := ⟨(-Complex.I) • (y : Op d), by
    have hy : star (y : Op d) = (y : Op d) := y.2
    change star ((-Complex.I) • (y : Op d)) = -((-Complex.I) • (y : Op d))
    rw [star_smul, hy]; simp⟩
  map_add' x y := by ext1; simp [smul_add]
  map_smul' r x := by ext1; simp [smul_comm Complex.I r]
  left_inv x := by ext1; simp [smul_smul]
  right_inv y := by ext1; simp [smul_smul]

lemma finrank_herm (d : ℕ) : Module.finrank ℝ (Herm d) = d ^ 2 := by
  have : Module.Finite ℝ (selfAdjoint (Op d)) := inferInstanceAs (Module.Finite ℝ (Herm d))
  have : Module.Finite ℝ (skewAdjoint (Op d)) :=
    inferInstanceAs (Module.Finite ℝ (skewAdjoint.submodule ℝ (Op d)))
  have e := StarModule.decomposeProdAdjoint ℝ (Op d)
  have h1 := e.finrank_eq
  rw [Module.finrank_prod] at h1
  have h2 : Module.finrank ℝ (skewAdjoint (Op d)) = Module.finrank ℝ (Herm d) :=
    (skewEquiv d).finrank_eq
  have h3 : Module.finrank ℝ (Op d) = d * d * 2 := by
    rw [Module.finrank_matrix, Complex.finrank_real_complex]; simp
  have h4 : Module.finrank ℝ (selfAdjoint (Op d)) = Module.finrank ℝ (Herm d) := rfl
  rw [h4, h2, h3] at h1
  nlinarith

lemma finrank_space (d : ℕ) (hd : 0 < d) : Module.finrank ℝ (Space d) = gaussDim d := by
  have hs : Function.Surjective (trRe d) := by
    intro t
    refine ⟨⟨((t / d : ℝ) : ℂ) • (1 : Op d), ?_⟩, ?_⟩
    · change star (((t / d : ℝ) : ℂ) • (1 : Op d)) = ((t / d : ℝ) : ℂ) • (1 : Op d)
      rw [star_smul]; simp
    · change ((((t / d : ℝ) : ℂ) • (1 : Op d)).trace).re = t
      rw [Matrix.trace_smul, Matrix.trace_one]
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      simp; field_simp
  have h := LinearMap.finrank_range_add_finrank_ker (trRe d)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, finrank_herm] at h
  change Module.finrank ℝ (TL d) = d ^ 2 - 1
  unfold TL; omega

/-- An `Encoding d` exists for every `d ≥ 1`: an orthonormal basis (for `⟨A,B⟩ = Re tr(AB)`)
of the real space of traceless Hermitian `d × d` matrices, which has dimension `d² - 1`. -/
theorem exists_encoding (d : ℕ) (hd : 0 < d) : Nonempty (Encoding d) := by
  classical
  let b := (stdOrthonormalBasis ℝ (Space d)).reindex (finCongr (finrank_space d hd))
  refine ⟨{ basis := fun i => toOp d (b i),
              hermitian := fun i => toOp_herm _,
              traceless := fun i => toOp_trace _,
              orthonormal := fun i j => ?_,
              spanning := fun A hA htr => ?_ }⟩
  · have := orthonormal_iff_ite.mp b.orthonormal i j
    rw [inner_def] at this; exact this
  · have hmem : (⟨A, hA⟩ : Herm d) ∈ TL d := by
      change (A.trace).re = 0
      rw [htr]; simp
    let x : Space d := (⟨⟨A, hA⟩, hmem⟩ : TL d)
    refine ⟨fun i => b.repr x i, ?_⟩
    have h2 := congrArg (toOp d) (b.sum_repr x)
    rw [map_sum] at h2
    simp only [map_smul] at h2
    exact h2.symm


/-! ## Validity: small perturbations give density matrices -/


lemma pert_herm {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d)) :
    (perturbation E θ).IsHermitian := by
  unfold perturbation Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.conjTranspose_smul, (E.hermitian i).eq]
  simp

lemma pert_trace {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d)) :
    (perturbation E θ).trace = 0 := by
  unfold perturbation
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [Matrix.trace_smul, E.traceless i, smul_zero]

lemma quad_bound {d : ℕ} (A : Op d) (x : Fin d → ℂ) :
    -(opNorm A * (star x ⬝ᵥ x).re) ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  set X : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ (A *ᵥ x) = inner ℂ X (Matrix.toEuclideanCLM (𝕜 := ℂ) A X) := by
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have h2 : (star x ⬝ᵥ x).re = ‖X‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rfl
  rw [h1, h2]
  have h3 : ‖inner ℂ X (Matrix.toEuclideanCLM (𝕜 := ℂ) A X)‖ ≤ opNorm A * ‖X‖ ^ 2 := by
    calc _ ≤ ‖X‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A X‖ := norm_inner_le_norm _ _
      _ ≤ ‖X‖ * (opNorm A * ‖X‖) := by
          gcongr; exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm X
      _ = _ := by ring
  have h4 := Complex.abs_re_le_norm (inner ℂ X (Matrix.toEuclideanCLM (𝕜 := ℂ) A X))
  have h5 := neg_abs_le (inner ℂ X (Matrix.toEuclideanCLM (𝕜 := ℂ) A X)).re
  linarith

lemma density_of_small {d : ℕ} (hd : 0 < d) (E : Encoding d) (θ : Vec (gaussDim d))
    (h : opNorm (perturbation E θ) ≤ 1 / (2 * (d : ℝ))) :
    ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hH : (encoded E θ).IsHermitian := by
    unfold encoded
    refine Matrix.IsHermitian.add ?_ (pert_herm E θ)
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul]; simp
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun x => ?_), ?_⟩
  · have him := hH.im_star_dotProduct_mulVec_self x
    have hq := quad_bound (perturbation E θ) x
    have hsplit : star x ⬝ᵥ (encoded E θ *ᵥ x) =
        Complex.ofReal (1 / (d : ℝ)) * (star x ⬝ᵥ x) + star x ⬝ᵥ (perturbation E θ *ᵥ x) := by
      unfold encoded
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul]
      congr 1
    have hxx : 0 ≤ (star x ⬝ᵥ x).re := by
      have := dotProduct_star_self_nonneg x
      exact (Complex.nonneg_iff.mp this).1
    rw [Complex.nonneg_iff]
    refine ⟨?_, by simpa using him.symm⟩
    rw [hsplit, Complex.add_re, Complex.re_ofReal_mul]
    have : opNorm (perturbation E θ) * (star x ⬝ᵥ x).re ≤ 1 / (2 * d) * (star x ⬝ᵥ x).re :=
      mul_le_mul_of_nonneg_right h hxx
    have h2 : 1 / (2 * (d : ℝ)) * (star x ⬝ᵥ x).re ≤ 1 / d * (star x ⬝ᵥ x).re := by
      gcongr; linarith
    linarith
  · unfold encoded
    rw [Matrix.trace_add, pert_trace, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, add_zero]
    rw [Complex.real_smul]; push_cast; field_simp


/-! ## Measure-theoretic facts about query laws and couplings -/


instance prior_prob (D : ℕ) (v : ℝ) : IsProbabilityMeasure (gaussianPrior D v) := by
  unfold gaussianPrior; infer_instance

lemma meas_prefix (n j : ℕ) : Measurable (fun y : Fin n → ℝ => responsePrefix y j) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  unfold responsePrefix
  by_cases h : i < n
  · by_cases h' : i < j
    · simp only [h, h', dif_pos, if_true]; exact measurable_pi_apply _
    · simp only [h, h', dif_pos, if_false]; exact measurable_const
  · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const

variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma meas_pdf {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable (fun x => gaussianPDFReal (f x) 1 (g x)) := by
  unfold gaussianPDFReal
  exact measurable_const.mul (Real.measurable_exp.comp
    (((hg.sub hf).pow_const 2).neg.div_const _))

lemma meas_cd (S : QueryPolicy D Ω) (n : ℕ) :
    Measurable (fun p : Vec D × (S.Seed × (Fin n → ℝ)) => conditionalDensity S n p.1 p.2) := by
  unfold conditionalDensity
  refine Finset.measurable_prod _ (fun j _ => ?_)
  have h1 : Measurable (fun p : Vec D × (S.Seed × (Fin n → ℝ)) => p.2.1) := by fun_prop
  have h2 : Measurable (fun p : Vec D × (S.Seed × (Fin n → ℝ)) => p.2.2) := by fun_prop
  have h3 : Measurable (fun p : Vec D × (S.Seed × (Fin n → ℝ)) => responsePrefix p.2.2 j) :=
    (meas_prefix n j).comp h2
  have hq : ∀ i, Measurable
      (fun p : Vec D × (S.Seed × (Fin n → ℝ)) =>
        S.query j (p.2.1, responsePrefix p.2.2 j) i) := by
    intro i
    exact (S.measurable_query j i).comp (h1.prodMk h3)
  have hdot : Measurable (fun p : Vec D × (S.Seed × (Fin n → ℝ)) =>
      dot (S.query j (p.2.1, responsePrefix p.2.2 j)) p.1) := by
    unfold dot
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact (hq i).mul ((measurable_pi_apply i).comp measurable_fst)
  have h5 : Measurable (fun p : Vec D × (S.Seed × (Fin n → ℝ)) => p.2.2 j) := by
    fun_prop
  exact meas_pdf hdot h5

lemma pdf_le_one (m x : ℝ) : gaussianPDFReal m 1 x ≤ 1 := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  have h1 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
  have h2 : Real.exp (-(x - m) ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := sq_nonneg (x - m); linarith
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := by ring

lemma cd_nonneg (S : QueryPolicy D Ω) (n : ℕ) (θ : Vec D) (h : S.Seed × (Fin n → ℝ)) :
    0 ≤ conditionalDensity S n θ h :=
  Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)

lemma cd_le_one (S : QueryPolicy D Ω) (n : ℕ) (θ : Vec D) (h : S.Seed × (Fin n → ℝ)) :
    conditionalDensity S n θ h ≤ 1 :=
  Finset.prod_le_one (fun _ _ => gaussianPDFReal_nonneg _ _ _) (fun _ _ => pdf_le_one _ _)

lemma queryLaw_apply (S : QueryPolicy D Ω) (n : ℕ) (v : ℝ) {T : Set (S.Seed × (Fin n → ℝ))}
    (hT : MeasurableSet T) :
    queryLaw S n v T = ∫⁻ θ, queryLawAt S n θ T ∂gaussianPrior D v := by
  have := S.seed_probability
  unfold queryLaw queryLawAt
  rw [withDensity_apply _ hT]
  simp_rw [withDensity_apply _ hT]
  have hint : ∀ h : S.Seed × (Fin n → ℝ), ENNReal.ofReal (queryDensity S n v h) =
      ∫⁻ θ, ENNReal.ofReal (conditionalDensity S n θ h) ∂gaussianPrior D v := by
    intro h
    unfold queryDensity
    have hm : Measurable (fun θ : Vec D => conditionalDensity S n θ h) :=
      Measurable.of_uncurry_right (f := fun θ h => conditionalDensity S n θ h) (meas_cd S n)
    refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ (fun θ => cd_nonneg S n θ h))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun θ => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (cd_nonneg S n θ h)]
    exact cd_le_one S n θ h
  simp_rw [hint]
  refine lintegral_lintegral_swap ?_
  refine (Measurable.ennreal_ofReal ?_).aemeasurable
  have := (meas_cd S n).comp (measurable_swap (α := S.Seed × (Fin n → ℝ)) (β := Vec D))
  rw [Function.comp_def] at this
  exact this

lemma meas_queryLawAt (S : QueryPolicy D Ω) (n : ℕ) {T : Set (S.Seed × (Fin n → ℝ))}
    (hT : MeasurableSet T) : Measurable (fun θ => queryLawAt S n θ T) := by
  have := S.seed_probability
  unfold queryLawAt
  simp_rw [withDensity_apply _ hT]
  exact ((meas_cd S n).ennreal_ofReal).lintegral_prod_right'

/-- Agreement probability `≥ 0.99` controls the event probabilities. -/
lemma coupling_le {Ω' : Type*} [MeasurableSpace Ω'] {μ ν : Measure Ω'}
    (c : Coupling Ω' μ ν (99/100)) {B : Set Ω'} (hB : MeasurableSet B) :
    ν B ≤ μ B + ENNReal.ofReal (1/100) := by
  let _ := c.spaceMS
  have := c.probability
  have hR : ν B = c.law (c.right ⁻¹' B) := by
    have h := congrArg (fun m : Measure Ω' => m B) c.right_law
    rw [Measure.map_apply c.right_measurable hB] at h
    exact h.symm
  have hL : μ B = c.law (c.left ⁻¹' B) := by
    have h := congrArg (fun m : Measure Ω' => m B) c.left_law
    rw [Measure.map_apply c.left_measurable hB] at h
    exact h.symm
  have hsub : c.right ⁻¹' B ⊆ c.left ⁻¹' B ∪ c.eventᶜ := by
    intro x hx
    by_cases he : x ∈ c.event
    · left; show c.left x ∈ B; rw [c.agree x he]; exact hx
    · right; exact he
  have hc : c.law c.eventᶜ ≤ ENNReal.ofReal (1/100) := by
    rw [prob_compl_eq_one_sub c.measurable_event]
    calc 1 - c.law c.event ≤ 1 - ENNReal.ofReal (99/100) := tsub_le_tsub_left c.large _
      _ = ENNReal.ofReal (1/100) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  rw [hR, hL]
  calc c.law (c.right ⁻¹' B) ≤ c.law (c.left ⁻¹' B ∪ c.eventᶜ) := measure_mono hsub
    _ ≤ c.law (c.left ⁻¹' B) + c.law c.eventᶜ := measure_union_le _ _
    _ ≤ _ := by gcongr


/-- TV lower bound for the query transcripts from a test event that succeeds on the good sets. -/
lemma tv_lower {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (S : QueryPolicy D Ω) (n : ℕ)
    (v₀ v₁ : ℝ) (A : Set Ω) (hA : MeasurableSet A) (G₀ G₁ : Set (Vec D))
    (hprob : ∀ θ, IsProbabilityMeasure (queryOutputLawAt S n θ))
    (hG₀ : gaussianPrior D v₀ G₀ᶜ ≤ ENNReal.ofReal (1/50))
    (hG₁ : gaussianPrior D v₁ G₁ᶜ ≤ ENNReal.ofReal (1/50))
    (h₀ : ∀ θ ∈ G₀, ENNReal.ofReal (197/300) ≤ queryOutputLawAt S n θ Aᶜ)
    (h₁ : ∀ θ ∈ G₁, ENNReal.ofReal (197/300) ≤ queryOutputLawAt S n θ A) :
    ENNReal.ofReal (1/4) ≤ totalVariation (queryLaw S n v₀) (queryLaw S n v₁) := by
  set g : S.Seed × (Fin n → ℝ) → Ω := fun h => S.output (h.1, responsePrefix h.2 n) with hgdef
  have hg : Measurable g :=
    S.measurable_output.comp (measurable_fst.prodMk ((meas_prefix n n).comp measurable_snd))
  have hAt : ∀ θ B, MeasurableSet B →
      queryLawAt S n θ (g ⁻¹' B) = queryOutputLawAt S n θ B := by
    intro θ B hB; unfold queryOutputLawAt; rw [Measure.map_apply hg hB]
  have low : ∀ (v : ℝ) (G : Set (Vec D)) (B : Set Ω), MeasurableSet B →
      gaussianPrior D v Gᶜ ≤ ENNReal.ofReal (1/50) →
      (∀ θ ∈ G, ENNReal.ofReal (197/300) ≤ queryOutputLawAt S n θ B) →
      ENNReal.ofReal (197/300) * ENNReal.ofReal (49/50) ≤ queryLaw S n v (g ⁻¹' B) := by
    intro v G B hB hG hθ
    have hT := hg hB
    rw [queryLaw_apply S n v hT]
    have hmk := mul_meas_ge_le_lintegral₀ (μ := gaussianPrior D v)
      (meas_queryLawAt S n hT).aemeasurable (ENNReal.ofReal (197/300))
    refine le_trans ?_ hmk
    gcongr
    have hsub : G ⊆ {θ | ENNReal.ofReal (197/300) ≤ queryLawAt S n θ (g ⁻¹' B)} := by
      intro θ hθG; simp only [Set.mem_ofPred_eq]; rw [hAt θ B hB]; exact hθ θ hθG
    refine le_trans ?_ (measure_mono hsub)
    have h1 : (1 : ℝ≥0∞) ≤ gaussianPrior D v G + gaussianPrior D v Gᶜ := by
      rw [← measure_univ (μ := gaussianPrior D v)]; exact measure_univ_le_add_compl G
    have h2 : ENNReal.ofReal (49/50) + ENNReal.ofReal (1/50) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    calc ENNReal.ofReal (49/50) = 1 - ENNReal.ofReal (1/50) := by
          rw [← h2, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
      _ ≤ gaussianPrior D v G := by
          rw [tsub_le_iff_right]; exact h1.trans (by gcongr)
  have q1 := low v₁ G₁ A hA hG₁ h₁
  have q0c := low v₀ G₀ Aᶜ hA.compl hG₀ h₀
  rw [Set.preimage_compl] at q0c
  set T := g ⁻¹' A with hTdef
  have hT : MeasurableSet T := hg hA
  have htot : queryLaw S n v₀ T + queryLaw S n v₀ Tᶜ = 1 := by
    rw [measure_add_measure_compl hT, queryLaw_apply S n v₀ MeasurableSet.univ]
    have : ∀ θ, queryLawAt S n θ Set.univ = 1 := by
      intro θ; rw [← Set.preimage_univ (f := g), hAt θ _ MeasurableSet.univ]; exact measure_univ
    simp_rw [this]; simp
  have hTV : queryLaw S n v₁ T - queryLaw S n v₀ T ≤
      totalVariation (queryLaw S n v₀) (queryLaw S n v₁) := by
    unfold totalVariation
    exact le_iSup_of_le (⟨T, hT⟩ : {A : Set _ // MeasurableSet A}) (le_max_right _ _)
  refine le_trans ?_ hTV
  have hfin : queryLaw S n v₀ Tᶜ ≠ ⊤ := by
    intro h; rw [h] at htot; simp at htot
  have hfin0 : queryLaw S n v₀ T ≠ ⊤ := by
    intro h; rw [h] at htot; simp at htot
  have hkey : ENNReal.ofReal (1/4) + queryLaw S n v₀ T ≤ queryLaw S n v₁ T := by
    rw [← ENNReal.add_le_add_iff_right hfin, add_assoc, htot]
    calc ENNReal.ofReal (1/4) + 1 ≤ ENNReal.ofReal (197/300) * ENNReal.ofReal (49/50) +
          ENNReal.ofReal (197/300) * ENNReal.ofReal (49/50) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ ≤ _ := add_le_add q1 q0c
  exact ENNReal.le_sub_of_add_le_right hfin0 hkey

/-! ## Arithmetic -/


lemma gaussDim_cast (d : ℕ) (hd : 1 ≤ d) : ((gaussDim d : ℕ) : ℝ) = (d : ℝ) ^ 2 - 1 := by
  unfold gaussDim
  have : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ hd
  push_cast [Nat.cast_sub this]
  ring

lemma priorV0_pos (c₀ : ℝ) (hc₀ : 0 < c₀) (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    0 < priorV0 c₀ d ε := by
  unfold priorV0
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 < min 1 ((d : ℝ) * ε) := lt_min one_pos (by positivity)
  positivity

lemma D_alpha_v0 (c₀ : ℝ) (hc₀ : 0 < c₀) (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    (gaussDim d : ℝ) * priorAlpha c₀ d ε * priorV0 c₀ d ε = 10 * ε / d := by
  have hv := priorV0_pos c₀ hc₀ d (by omega) ε hε
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (0 : ℝ) < gaussDim d := by rw [gaussDim_cast d (by omega)]; nlinarith
  unfold priorAlpha
  field_simp

lemma d_D_v0_le (c₀ : ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ < 1) (d : ℕ) (hd : 2 ≤ d) (ε : ℝ)
    (hε : 0 < ε) : (d : ℝ) * ((gaussDim d : ℝ) * priorV0 c₀ d ε) ≤ 1 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [gaussDim_cast d (by omega)]
  unfold priorV0
  have hb : min 1 ((d : ℝ) * ε) ≤ 1 := min_le_left _ _
  have hb0 : 0 < min 1 ((d : ℝ) * ε) := lt_min one_pos (by positivity)
  have h1 : c₀ * min 1 ((d : ℝ) * ε) ≤ 1 := by nlinarith
  have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
  rw [show (d : ℝ) * (((d : ℝ) ^ 2 - 1) * (c₀ * min 1 ((d : ℝ) * ε) / (d : ℝ) ^ 3)) =
    ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 * (c₀ * min 1 ((d : ℝ) * ε)) by field_simp]
  have h2 : ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h3 : 0 ≤ ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 := by
    apply div_nonneg _ (by positivity); nlinarith
  nlinarith

/-- The threshold test separates the two purity windows. -/
lemma separation (c₀ : ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ < 1) (d : ℕ) (hd : 2 ≤ d) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (p o : ℝ)
    (hp : |p - purityCenter c₀ d ε 1| ≤ ε / d) (ho : |o - p| ≤ ε * p) :
    (1 + ε) * (purityCenter c₀ d ε 0 + ε / d) < o := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hK := d_D_v0_le c₀ hc₀ hc₁ d hd ε hε
  have hA := D_alpha_v0 c₀ hc₀ d hd ε hε
  have hv := priorV0_pos c₀ hc₀ d (by omega) ε hε
  have hD : (0 : ℝ) ≤ gaussDim d := Nat.cast_nonneg _
  have hc1 : purityCenter c₀ d ε 1 = purityCenter c₀ d ε 0 + 10 * ε / d := by
    unfold purityCenter priorV
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [← hA]; ring
  have hc0 : purityCenter c₀ d ε 0 = 1 / d + (gaussDim d : ℝ) * priorV0 c₀ d ε := by
    unfold purityCenter priorV; simp
  rw [hc1] at hp
  obtain ⟨hp1, -⟩ := abs_le.mp hp
  obtain ⟨ho1, -⟩ := abs_le.mp ho
  set K := (gaussDim d : ℝ) * priorV0 c₀ d ε with hKdef
  have hK0 : 0 ≤ K := mul_nonneg hD hv.le
  rw [hc0]
  have hdpos : (0 : ℝ) < d := by linarith
  -- multiply through by d
  have e1 : 1 / (d : ℝ) + K + 10 * ε / d - ε / d = (1 + d * K + 9 * ε) / d := by
    field_simp; ring
  have e2 : 1 / (d : ℝ) + K + ε / d = (1 + d * K + ε) / d := by field_simp
  rw [hc0] at hp1
  have hp2 : 1 / (d : ℝ) + K + 10 * ε / d - ε / d ≤ p := by linarith
  rw [e2]
  have hp' : (1 + d * K + 9 * ε) ≤ p * d := by rwa [e1, div_le_iff₀ hdpos] at hp2
  have hgoal : (1 + ε) * (1 + d * K + ε) < (1 - ε) * (p * d) := by
    have : (1 - ε) * (1 + d * K + 9 * ε) ≤ (1 - ε) * (p * d) :=
      mul_le_mul_of_nonneg_left hp' (by linarith)
    nlinarith
  have : (1 + ε) * ((1 + d * K + ε) / d) < (1 - ε) * p := by
    rw [mul_div_assoc', div_lt_iff₀ hdpos]; nlinarith
  linarith

lemma sqrt_step (x n v α : ℝ) (hx : 0 ≤ x) (hn : 0 ≤ n) (hv : 0 < v) (hα : 0 < α)
    (key : 1 / 4 ≤ x * Real.sqrt n * |Real.sqrt ((1 + α) * v) - Real.sqrt v|) :
    1 / 4 ≤ x ^ 2 * n * v * α ^ 2 := by
  set s := Real.sqrt v with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hv
  have hss : s ^ 2 = v := Real.sq_sqrt hv.le
  have hup : Real.sqrt ((1 + α) * v) ≤ s * (1 + α / 2) := by
    rw [show s * (1 + α / 2) = Real.sqrt ((s * (1 + α / 2)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, hss]
    nlinarith [sq_nonneg α]
  have hlo : s ≤ Real.sqrt ((1 + α) * v) := by
    rw [hs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have habs : |Real.sqrt ((1 + α) * v) - s| ≤ s * α / 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  set r := Real.sqrt n with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = n := Real.sq_sqrt hn
  have k2 : 1 / 2 ≤ x * r * s * α := by
    have : x * r * |Real.sqrt ((1 + α) * v) - s| ≤ x * r * (s * α / 2) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    linarith
  have h0 : 0 ≤ x * r * s * α := by positivity
  have : (1 / 2 : ℝ) ^ 2 ≤ (x * r * s * α) ^ 2 := pow_le_pow_left₀ (by norm_num) k2 2
  have e : (x * r * s * α) ^ 2 = x ^ 2 * r ^ 2 * s ^ 2 * α ^ 2 := by ring
  rw [e, hrr, hss] at this
  linarith

lemma bound_step (c₀ d ε n D v β : ℝ) (hc₀ : 0 < c₀) (hd : 2 ≤ d) (hε : 0 < ε) (_hn : 0 ≤ n)
    (hD : D = d ^ 2 - 1) (hβ0 : 0 < β) (hv : v = c₀ * β / d ^ 3)
    (k3 : 1 / 4 ≤ d ^ 2 * n * v * (10 * ε / (D * d * v)) ^ 2) :
    c₀ * d * β ≤ 1600 * ε ^ 2 * n := by
  have hdpos : 0 < d := by linarith
  have hv0 : 0 < v := by rw [hv]; positivity
  have hDpos : 0 < D := by rw [hD]; nlinarith
  have k4 : D ^ 2 * v ≤ 400 * ε ^ 2 * n := by
    have : d ^ 2 * n * v * (10 * ε / (D * d * v)) ^ 2 = 100 * ε ^ 2 * n / (D ^ 2 * v) := by
      field_simp; ring
    rw [this, le_div_iff₀ (by positivity)] at k3
    linarith
  have hD2 : d ^ 4 / 4 ≤ D ^ 2 := by
    rw [hD]
    have h4 : (4 : ℝ) ≤ d ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ d ^ 2) (by linarith : (0 : ℝ) ≤ 3 / 4 * d ^ 2 - 2)]
  have h5 : d ^ 4 / 4 * v ≤ D ^ 2 * v := mul_le_mul_of_nonneg_right hD2 hv0.le
  have e : d ^ 4 / 4 * v = c₀ * d * β / 4 := by rw [hv]; field_simp
  linarith

lemma min_step (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    min (d / ε ^ 2) (d ^ 2 / ε) ≤ d * min 1 (d * ε) / ε ^ 2 := by
  rcases le_total 1 (d * ε) with h | h
  · rw [min_eq_left h, mul_one]; exact min_le_left _ _
  · rw [min_eq_right h]
    have : d * (d * ε) / ε ^ 2 = d ^ 2 / ε := by field_simp
    rw [this]; exact min_le_right _ _

/-- Final arithmetic: from the TV comparison to the copy-complexity bound. -/
lemma final_alg (c₀ C : ℝ) (hc₀ : 0 < c₀) (hC : 0 < C) (d : ℕ) (hd : 2 ≤ d) (ε : ℝ)
    (hε : 0 < ε) (N : ℕ)
    (key : 1 / 4 ≤ (d : ℝ) * Real.sqrt (⌈C * (N : ℝ)⌉₊ : ℝ) *
      |Real.sqrt (priorV c₀ d ε 1) - Real.sqrt (priorV c₀ d ε 0)|) :
    c₀ / (1600 * (C + 1)) * min ((d : ℝ) / ε ^ 2) ((d : ℝ) ^ 2 / ε) ≤ N := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hv := priorV0_pos c₀ hc₀ d (by omega) ε hε
  have hA := D_alpha_v0 c₀ hc₀ d hd ε hε
  have hDc := gaussDim_cast d (by omega)
  have hDpos : (0 : ℝ) < gaussDim d := by rw [hDc]; nlinarith
  have hα : 0 < priorAlpha c₀ d ε := by unfold priorAlpha; positivity
  have hV0 : priorV c₀ d ε 0 = priorV0 c₀ d ε := by simp [priorV]
  have hV1 : priorV c₀ d ε 1 = (1 + priorAlpha c₀ d ε) * priorV0 c₀ d ε := by simp [priorV]
  rw [hV0, hV1] at key
  have k3 := sqrt_step _ _ _ _ hdpos.le (Nat.cast_nonneg _) hv hα key
  have hαe : priorAlpha c₀ d ε = 10 * ε / ((gaussDim d : ℝ) * d * priorV0 c₀ d ε) := rfl
  rw [hαe] at k3
  have hβ0 : 0 < min 1 ((d : ℝ) * ε) := lt_min one_pos (by positivity)
  have k5 := bound_step c₀ d ε _ _ _ _ hc₀ hdR hε (Nat.cast_nonneg _) hDc hβ0 rfl k3
  have hM := min_step (d : ℝ) ε hdpos hε
  set n' : ℕ := ⌈C * (N : ℝ)⌉₊ with hn'
  set M := min ((d : ℝ) / ε ^ 2) ((d : ℝ) ^ 2 / ε) with hMdef
  set β := min 1 ((d : ℝ) * ε) with hβ
  have k6 : c₀ * M ≤ 1600 * n' := by
    calc c₀ * M ≤ c₀ * (d * β / ε ^ 2) := mul_le_mul_of_nonneg_left hM hc₀.le
      _ = (c₀ * d * β) / ε ^ 2 := by ring
      _ ≤ (1600 * ε ^ 2 * n') / ε ^ 2 := by gcongr
      _ = 1600 * n' := by field_simp
  have hMpos : 0 < M := lt_min (by positivity) (by positivity)
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have : n' = 0 := by rw [hn', h]; simp
      rw [this] at k6; simp at k6
      have : 0 < c₀ * M := mul_pos hc₀ hMpos
      linarith
    · exact h
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (n' : ℝ) < C * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hceil : (n' : ℝ) ≤ (C + 1) * N := by linarith
  have hpos : 0 < 1600 * (C + 1) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

end AuxPL

/-- From a coupling and a success guarantee to a lower bound on the simulated event. -/
lemma aux_precision_lower_event {Ω' : Type*} [MeasurableSpace Ω'] {μ ν : Measure Ω'}
    (c : Coupling Ω' μ ν (99/100)) {B S' : Set Ω'} (hB : MeasurableSet B) (hS : S' ⊆ B)
    (hsucc : ENNReal.ofReal (2/3) ≤ ν S') : ENNReal.ofReal (197/300) ≤ μ B := by
  have h1 := AuxPL.coupling_le c hB
  have h2 : ENNReal.ofReal (2/3) ≤ μ B + ENNReal.ofReal (1/100) :=
    hsucc.trans ((measure_mono hS).trans h1)
  have h3 : ENNReal.ofReal (2/3) = ENNReal.ofReal (197/300) + ENNReal.ofReal (1/100) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [h3] at h2
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2

theorem solution : ∃ (c ε₀ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < ε₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∀ (N : ℕ) (P : Protocol d), Succeeds P N ε →
    c * min ((d : ℝ)/ε^2) ((d : ℝ)^2/ε) ≤ (N : ℝ) := by
  obtain ⟨cv, hcv0, hcv1, hval⟩ := IncoherentPurity.Adaptive.encoding_validity
  obtain ⟨cs, hcs0, hcs1, hsep⟩ := IncoherentPurity.Adaptive.encoding_separation
  obtain ⟨C, hC, hsim⟩ := IncoherentPurity.Adaptive.povm_simulation
  set c₀ := min cv cs with hc₀def
  have hc₀ : 0 < c₀ := lt_min hcv0 hcs0
  have hc₀1 : c₀ < 1 := lt_of_le_of_lt (min_le_left _ _) hcv1
  obtain ⟨d₁, ε₁, hd₁, hε₁, hV⟩ := hval c₀ hc₀ (min_le_left _ _)
  obtain ⟨d₂, ε₂, hd₂, hε₂, hS⟩ := hsep c₀ hc₀ (min_le_right _ _)
  refine ⟨c₀ / (1600 * (C + 1)), min (min ε₁ ε₂) (1/10), max d₁ d₂, by positivity,
    lt_min (lt_min hε₁ hε₂) (by norm_num), lt_max_of_lt_left hd₁, ?_⟩
  intro d hd ε hε hεle N P hP
  have hdd₁ : d₁ ≤ d := le_trans (le_max_left _ _) hd
  have hdd₂ : d₂ ≤ d := le_trans (le_max_right _ _) hd
  have hd2 : 2 ≤ d := by omega
  have hdpos : 0 < d := by omega
  have hε1 : ε ≤ ε₁ := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₂ := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε10 : ε ≤ 1/10 := hεle.trans (min_le_right _ _)
  obtain ⟨-, hbad⟩ := hV d hdd₁ ε hε hε1
  obtain ⟨-, hgood⟩ := hS d hdd₂ ε hε hε2
  obtain ⟨E⟩ := AuxPL.exists_encoding d hdpos
  obtain ⟨hgoodE, -⟩ := hgood E
  obtain ⟨S, hSb, hSprob, hScpl⟩ := hsim d hdpos E N P
  set n' := ⌈C * (N : ℝ)⌉₊ with hn'
  set τ := (1 + ε) * (purityCenter c₀ d ε 0 + ε / d) with hτ
  set A : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) := {g | τ < P.output g} with hAdef
  have hA : MeasurableSet A := measurableSet_lt measurable_const P.measurable_output
  set Gd : Set (Vec (gaussDim d)) := {θ | opNorm (perturbation E θ) ≤ 1 / (2 * (d : ℝ))}
    with hGd
  set G : Fin 2 → Set (Vec (gaussDim d)) := fun i => goodPuritySet E c₀ ε i ∩ Gd with hGdef
  have hGc : ∀ i, gaussianPrior (gaussDim d) (priorV c₀ d ε i) (G i)ᶜ ≤ ENNReal.ofReal (1/50) := by
    intro i
    have hsub : (G i)ᶜ ⊆ (goodPuritySet E c₀ ε i)ᶜ ∪
        {θ | opNorm (perturbation E θ) > 1 / (2 * (d : ℝ))} := by
      intro θ hθ
      simp only [hGdef, hGd, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        not_and_or, not_le] at hθ
      rcases hθ with h | h
      · exact Or.inl h
      · exact Or.inr h
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1/100) + ENNReal.ofReal (1/100) := add_le_add (hgoodE i) (hbad E i)
      _ = ENNReal.ofReal (1/50) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  -- the test event succeeds on the good sets
  have hev : ∀ i : Fin 2, ∀ θ ∈ G i, ∀ B : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome))),
      MeasurableSet B →
      (∀ (ρ : State d), ρ.val = encoded E θ → ∀ g, |P.output g - powerSum ρ.val 2| ≤
        ε * powerSum ρ.val 2 → g ∈ B) →
      ENNReal.ofReal (197/300) ≤ queryOutputLawAt S n' θ B := by
    intro i θ hθ B hB himp
    have hop : opNorm (perturbation E θ) ≤ 1 / (2 * (d : ℝ)) := hθ.2
    have hρ := AuxPL.density_of_small hdpos E θ hop
    obtain ⟨cpl⟩ := hScpl θ hρ hop
    exact aux_precision_lower_event cpl hB (fun g hg => himp ⟨encoded E θ, hρ⟩ rfl g hg)
      (hP ⟨encoded E θ, hρ⟩)
  have h₁ : ∀ θ ∈ G 1, ENNReal.ofReal (197/300) ≤ queryOutputLawAt S n' θ A := by
    intro θ hθ
    refine hev 1 θ hθ A hA (fun ρ hρ g hg => ?_)
    rw [hρ] at hg
    exact AuxPL.separation c₀ hc₀ hc₀1 d hd2 ε hε hε10 _ _ hθ.1 hg
  have h₀ : ∀ θ ∈ G 0, ENNReal.ofReal (197/300) ≤ queryOutputLawAt S n' θ Aᶜ := by
    intro θ hθ
    refine hev 0 θ hθ Aᶜ hA.compl (fun ρ hρ g hg => ?_)
    rw [hρ] at hg
    have hp : |powerSum (encoded E θ) 2 - purityCenter c₀ d ε 0| ≤ ε / d := hθ.1
    simp only [hAdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    obtain ⟨-, hp1⟩ := abs_le.mp hp
    obtain ⟨-, ho1⟩ := abs_le.mp hg
    rw [hτ]
    have : powerSum (encoded E θ) 2 ≤ purityCenter c₀ d ε 0 + ε / d := by linarith
    nlinarith
  have hTV := AuxPL.tv_lower S n' (priorV c₀ d ε 0) (priorV c₀ d ε 1) A hA (G 0) (G 1)
    hSprob (hGc 0) (hGc 1) h₀ h₁
  have hv0 : 0 ≤ priorV c₀ d ε 0 := by
    simp only [priorV, Fin.isValue, ↓reduceIte]
    exact (AuxPL.priorV0_pos c₀ hc₀ d (by omega) ε hε).le
  have hv1 : 0 ≤ priorV c₀ d ε 1 := by
    simp only [priorV, Fin.isValue, one_ne_zero, ↓reduceIte]
    have := (AuxPL.priorV0_pos c₀ hc₀ d (by omega) ε hε)
    have : 0 ≤ priorAlpha c₀ d ε := by
      unfold priorAlpha
      have : (0 : ℝ) ≤ gaussDim d := Nat.cast_nonneg _
      positivity
    positivity
  have hGT := IncoherentPurity.Adaptive.gaussian_testing S n' (d : ℝ) _ _ hSb hv0 hv1
  have hle := hTV.trans hGT
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  exact AuxPL.final_alg c₀ C hc₀ hC d hd2 ε hε N hle
