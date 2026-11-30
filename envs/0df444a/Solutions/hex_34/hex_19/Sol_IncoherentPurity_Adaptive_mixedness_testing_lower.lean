-- Prove2me | solution 1 for IncoherentPurity.Adaptive.mixedness_testing_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:50:58.657082+00:00
-- url     : https://prove2.me/submissions/949ce9f0-6389-4f0d-b213-c1c22abb86f0

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_e6.hex_78.Thm_IncoherentPurity_Adaptive_tilt_representation
import Theorems.hex_94.hex_c5.Thm_IncoherentPurity_Adaptive_mixedness_likelihood_core

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

namespace AuxMTL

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

end AuxMTL

namespace AuxMTL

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

end AuxMTL

namespace AuxMTL
variable {d : ℕ} (P : Protocol d)
def stepK (n : ℕ) (ρ : State d) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  (P.step n (ρ,h)).map (fun y => (h.1, fun i => if i = n then Sum.inr y else h.2 i))

def updG (n : ℕ) (p : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome) :
    P.Seed × (ℕ → (Unit ⊕ P.Outcome)) :=
  (p.1.1, fun i => if i = n then Sum.inr p.2 else p.1.2 i)

lemma measurable_updG (n : ℕ) : Measurable (updG P n) := by
  unfold updG
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases hi : i = n
  · simp only [hi, if_true]; exact measurable_inr.comp measurable_snd
  · simp only [hi, if_false]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)

lemma measurable_stepK (n : ℕ) (ρ : State d) : Measurable (stepK P n ρ) := by
  have := P.step_markov n
  let κ : Kernel (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) P.Outcome :=
    (P.step n).comap (fun h => (ρ,h)) (measurable_const.prodMk measurable_id)
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  have hG := measurable_updG P n
  have : (fun h => stepK P n ρ h s) = fun h => κ h (Prod.mk h ⁻¹' (updG P n ⁻¹' s)) := by
    funext h
    simp only [stepK, κ, Kernel.comap_apply]
    exact Measure.map_apply (hG.comp measurable_prodMk_left) hs
  rw [this]
  exact Kernel.measurable_kernel_prodMk_left (hG hs)

instance isProb_stepK (n : ℕ) (ρ : State d) (h) : IsProbabilityMeasure (stepK P n ρ h) := by
  have := P.step_markov n
  unfold stepK
  exact Measure.isProbabilityMeasure_map (measurable_updG P n |>.comp measurable_prodMk_left).aemeasurable

lemma transcriptLaw_succ (ρ : State d) (n : ℕ) :
    transcriptLaw P ρ (n+1) = (transcriptLaw P ρ n).bind (stepK P n ρ) := rfl

def initLaw : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  P.seedLaw.map (fun r => (r, fun _ => Sum.inl ()))

instance : IsProbabilityMeasure (initLaw P) := by
  have := P.seed_probability
  unfold initLaw
  exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable

lemma isProb_bind {μ : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))} [IsProbabilityMeasure μ]
    (n : ℕ) (ρ : State d) : IsProbabilityMeasure (μ.bind (stepK P n ρ)) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (measurable_stepK P n ρ).aemeasurable]
  simp

lemma transcript_isProb (ρ : State d) (n : ℕ) : IsProbabilityMeasure (transcriptLaw P ρ n) := by
  induction n with
  | zero => show IsProbabilityMeasure (initLaw P); infer_instance
  | succ n ih => rw [transcriptLaw_succ]; exact isProb_bind P n ρ

end AuxMTL

namespace AuxMTL

lemma excess_encoded {d : ℕ} (E : Encoding d) (θ : Vec (gaussDim d)) :
    excess (encoded E θ) = normSq θ := by
  have hc : centered (encoded E θ) = perturbation E θ := by
    unfold centered encoded; abel
  unfold excess
  rw [hc]
  unfold powerSum perturbation normSq dot
  rw [sq, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, E.orthonormal]
  simp [Finset.sum_ite_eq, Finset.mem_univ]

lemma encoded_zero {d : ℕ} (E : Encoding d) : encoded E 0 = (1 / (d : ℝ)) • (1 : Op d) := by
  unfold encoded perturbation; simp

end AuxMTL

open AuxMTL in
theorem solution : ∃ (c η₀ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < η₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∀ (N : ℕ) (P : Protocol d) (A : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))), MeasurableSet A →
    (∀ ρ : State d, ρ.val = (1 / (d : ℝ)) • (1 : Op d) →
      ENNReal.ofReal (2/3 : ℝ) ≤ transcriptLaw P ρ N A) →
    (∀ ρ : State d, η^2 / (d : ℝ) < excess ρ.val →
      ENNReal.ofReal (2/3 : ℝ) ≤ transcriptLaw P ρ N Aᶜ) →
    c * ((d : ℝ) * Real.sqrt d / η^2) ≤ (N : ℝ) := by
  obtain ⟨c, η₀, d₀, hc, hη₀, hd₀, core⟩ := mixedness_likelihood_core
  refine ⟨c, η₀, d₀, hc, hη₀, hd₀, ?_⟩
  intro d hd η hη hηle N P A hA h0 h1
  by_contra hlt
  push Not at hlt
  have hdpos : 0 < d := by omega
  obtain ⟨E⟩ := exists_encoding d hdpos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hmm : ProjectiveMeasurementEquilibration.IsDensityMatrix ((1 / (d : ℝ)) • (1 : Op d)) := by
    rw [← encoded_zero E]
    refine density_of_small hdpos E 0 ?_
    have : perturbation E 0 = 0 := by unfold perturbation; simp
    rw [this]; unfold opNorm; simp
  set ρ₀ : State d := ⟨_, hmm⟩ with hρ₀
  obtain ⟨a, ham, hadapt, hpsd, hcent, htilt⟩ := tilt_representation hdpos E P N ρ₀ rfl
  have hprob : IsProbabilityMeasure (transcriptLaw P ρ₀ N) := transcript_isProb P ρ₀ N
  obtain ⟨v, U, hv, hU, hUgood, hUpos, hbound⟩ :=
    core d hd η hη hηle N hlt E P (transcriptLaw P ρ₀ N) hprob a ham hadapt hpsd hcent
  set π := gaussianPrior (gaussDim d) v
  have hπfin : π U ≠ ⊤ := by
    have : IsProbabilityMeasure π := by
      show IsProbabilityMeasure (Measure.pi _); infer_instance
    exact measure_ne_top π U
  have key := hbound Aᶜ hA.compl
  -- lower bound on the left-hand side
  have hlow : ENNReal.ofReal (2/3 : ℝ) * π U ≤
      ∫⁻ θ in U, (∫⁻ h in Aᶜ, ∏ t ∈ Finset.range N, ENNReal.ofReal (1 + dot (a t h) θ)
        ∂transcriptLaw P ρ₀ N) ∂π := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hU fun θ hθ => ?_
    obtain ⟨hop, hex⟩ := hUgood θ hθ
    have hρθ := density_of_small hdpos E θ hop
    have h1θ := h1 ⟨encoded E θ, hρθ⟩ (by simpa [excess_encoded] using hex)
    rw [htilt θ hρθ, withDensity_apply _ hA.compl] at h1θ
    exact h1θ
  have hAc : transcriptLaw P ρ₀ N Aᶜ ≤ ENNReal.ofReal (1/3 : ℝ) := by
    rw [prob_compl_eq_one_sub hA]
    have := h0 ρ₀ rfl
    calc 1 - transcriptLaw P ρ₀ N A ≤ 1 - ENNReal.ofReal (2/3 : ℝ) := tsub_le_tsub_left this 1
      _ = ENNReal.ofReal (1/3 : ℝ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  have hcomb : ENNReal.ofReal (2/3 : ℝ) * π U ≤ π U * ENNReal.ofReal (7/12 : ℝ) := by
    calc ENNReal.ofReal (2/3 : ℝ) * π U ≤ _ := hlow
      _ ≤ π U * (transcriptLaw P ρ₀ N Aᶜ + ENNReal.ofReal (1/4 : ℝ)) := key
      _ ≤ π U * (ENNReal.ofReal (1/3 : ℝ) + ENNReal.ofReal (1/4 : ℝ)) := by gcongr
      _ = π U * ENNReal.ofReal (7/12 : ℝ) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [mul_comm] at hcomb
  have := (ENNReal.mul_le_mul_iff_right hUpos.ne' hπfin).1 hcomb
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this
