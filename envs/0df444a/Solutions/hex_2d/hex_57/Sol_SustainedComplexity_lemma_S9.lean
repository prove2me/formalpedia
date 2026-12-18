-- Prove2me | solution 1 for SustainedComplexity.lemma_S9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:20:58.976049+00:00
-- url     : https://prove2.me/submissions/b104e2f0-0f27-43fa-9561-a8cc5f1d43f3

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open SustainedComplexity

section A
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma S13_conj_mul (U : Matrix.unitaryGroup ι ℂ) (d e : ι → ℂ) :
    ((U : Matrix ι ι ℂ) * Matrix.diagonal d * star (U : Matrix ι ι ℂ)) *
      ((U : Matrix ι ι ℂ) * Matrix.diagonal e * star (U : Matrix ι ι ℂ)) =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => d i * e i) * star (U : Matrix ι ι ℂ) := by
  have h : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  calc _ = (U : Matrix ι ι ℂ) * Matrix.diagonal d * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ))
        * Matrix.diagonal e * star (U : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc (U : Matrix ι ι ℂ), Matrix.diagonal_mul_diagonal]

lemma S13_conj_psd (U : Matrix.unitaryGroup ι ℂ) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ)).PosSemidef := by
  have h1 : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast hd i
  have := h1.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)
  simpa [Matrix.star_eq_conjTranspose] using this

lemma S13_spec (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

lemma S13_msqrt (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (msqrt A).PosSemidef ∧ msqrt A * msqrt A = A := by
  unfold msqrt
  rw [dif_pos hA.1]
  refine ⟨S13_conj_psd _ _ (fun i => Real.sqrt_nonneg _), ?_⟩
  rw [S13_conj_mul]
  conv_rhs => rw [S13_spec A hA.1]
  congr 2
  congr 1
  funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]

open scoped MatrixOrder in
lemma S13_unique (P Q : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : P * P = Q * Q) : P = Q := by
  have h1 := CFC.sqrt_mul_self P hP.nonneg
  have h2 := CFC.sqrt_mul_self Q hQ.nonneg
  rw [← h1, ← h2, h]

lemma S13_traceNorm_herm (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    ∃ S : Matrix ι ι ℂ, S.IsHermitian ∧ opNorm S ≤ 1 ∧ traceNorm X = ((S * X).trace).re := by
  set U := hX.eigenvectorUnitary with hU
  set l := hX.eigenvalues with hl
  refine ⟨(U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((SignType.sign (l i) : ℝ) : ℂ)) *
      star (U : Matrix ι ι ℂ), ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    congr 1
    funext i; simp
  · unfold opNorm
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    open scoped Matrix.Norms.L2Operator in
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Complex.norm_real]
    rcases lt_trichotomy (l i) 0 with h | h | h
    · simp [sign_neg h]
    · simp [h]
    · simp [sign_pos h]
  · have hXe := S13_spec X hX
    have habs : ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((SignType.sign (l i) : ℝ) : ℂ)) *
      star (U : Matrix ι ι ℂ)) * X = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((|l i| : ℝ) : ℂ)) *
      star (U : Matrix ι ι ℂ) := by
      conv_lhs => rw [hXe]
      rw [S13_conj_mul]
      congr 2
      congr 1
      funext i
      rw [← Complex.ofReal_mul]
      congr 1
      rcases lt_trichotomy (l i) 0 with h | h | h
      · simp [sign_neg h, abs_of_neg h]; rfl
      · simp [h]
      · simp [sign_pos h, abs_of_pos h]; rfl
    rw [habs]
    unfold traceNorm
    have hpsd : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
    have := S13_msqrt _ hpsd
    have habs2 := S13_conj_psd U (fun i => |l i|) (fun i => abs_nonneg _)
    rw [S13_unique _ _ this.1 habs2]
    rw [this.2, S13_conj_mul, hX.eq]
    conv_lhs => rw [hXe]
    rw [S13_conj_mul]
    congr 2
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
end A

section B
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma S13_restrict_glue (A : Finset S) (a : Config A) (e : Config ↥(Aᶜ : Finset S)) :
    restrict A (glue A a e) = a := by
  funext v; simp [restrict, glue]

lemma S13_glue_agree (A : Finset S) (a a' : Config A) (e e' : Config ↥(Aᶜ : Finset S)) :
    (∀ v, v ∉ A → glue A a e v = glue A a' e' v) ↔ e = e' := by
  constructor
  · intro h
    funext v
    have hv : v.1 ∉ A := Finset.mem_compl.mp v.2
    have := h v.1 hv
    simpa [glue, hv] using this
  · rintro rfl v hv
    simp [glue, hv]

def S13_glueEquiv (A : Finset S) : Config A × Config ↥(Aᶜ : Finset S) ≃ Config S where
  toFun p := glue A p.1 p.2
  invFun x := (restrict A x, fun v => x v.1)
  left_inv p := by
    ext v
    · simp [restrict, glue]
    · have hv : v.1 ∉ A := Finset.mem_compl.mp v.2
      simp [glue, hv]
  right_inv x := by
    funext v
    by_cases hv : v ∈ A <;> simp [glue, restrict, hv]

lemma S13_sum_glue {M : Type*} [AddCommMonoid M] (A : Finset S) (f : Config S → M) :
    ∑ x, f x = ∑ a : Config A, ∑ e : Config ↥(Aᶜ : Finset S), f (glue A a e) := by
  rw [← (S13_glueEquiv A).sum_comp, Fintype.sum_prod_type]
  rfl

lemma S13_trace_ptrace (A : Finset S) (O : Op A) (Y : Op S) :
    (O * ptrace A Y).trace = (embedOp A O * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptrace, embedOp]
  rw [S13_sum_glue A]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [S13_sum_glue A]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [S13_restrict_glue, S13_glue_agree]
  simp

lemma S13_expect_embed (A : Finset S) (O : Op A) (v : Vec S) :
    expect v (embedOp A O) =
      ∑ e : Config ↥(Aᶜ : Finset S), expect (fun a => v (glue A a e)) O := by
  simp only [expect, braket, Matrix.mulVec, dotProduct, embedOp]
  rw [S13_sum_glue A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [S13_sum_glue A]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [S13_restrict_glue, S13_glue_agree]
  simp

lemma S13_expect_le {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ)
    (hO : opNorm O ≤ 1) (w : ι → ℂ) : ‖expect w O‖ ≤ ∑ x, ‖w x‖ ^ 2 := by
  have h1 : expect w O = inner ℂ (WithLp.toLp 2 w : EuclideanSpace ℂ ι)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O (WithLp.toLp 2 w)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    simp [expect, braket, dotProduct, mul_comm]
  rw [h1]
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 w : EuclideanSpace ℂ ι)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O (WithLp.toLp 2 w))
  have h3 := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) O).le_opNorm (WithLp.toLp 2 w)
  have h4 : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  unfold opNorm at hO
  have h5 := norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℂ ι)
  nlinarith [mul_le_mul_of_nonneg_right hO h5]

lemma S13_expect_embed_le (A : Finset S) (O : Op A) (hO : opNorm O ≤ 1) (v : Vec S) :
    ‖expect v (embedOp A O)‖ ≤ ∑ x, ‖v x‖ ^ 2 := by
  rw [S13_expect_embed, S13_sum_glue A, Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  exact S13_expect_le O hO _

lemma S13_trace_ketbra {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) (v : ι → ℂ) :
    (B * ketbra v).trace = expect v B := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketbra, expect, braket, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma S13_trace_psd_le {ι : Type*} [Fintype ι] [DecidableEq ι] (E ρ : Matrix ι ι ℂ)
    (hE : ∀ v : ι → ℂ, ‖expect v E‖ ≤ ∑ x, ‖v x‖ ^ 2) (hρ : ρ.PosSemidef) :
    ‖(E * ρ).trace‖ ≤ (ρ.trace).re := by
  obtain ⟨B, rfl⟩ : ∃ B : Matrix ι ι ℂ, ρ = Bᴴ * B := by
    have h := S13_msqrt ρ hρ
    exact ⟨msqrt ρ, by rw [h.1.1.eq, h.2]⟩
  have h1 : (E * (Bᴴ * B)).trace = ∑ i, expect (fun x => star (B i x)) E := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, expect,
      braket, Matrix.mulVec, dotProduct, Finset.mul_sum, star_star]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ((Bᴴ * B).trace).re = ∑ i, ∑ x, ‖star (B i x)‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    rw [norm_star, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  rw [h1, h2]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hE _)
end B

section C
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma S13_basis (H : Matrix ι ι ℂ) (u : ι → ι → ℂ) (E : ι → ℝ) (hu : IsONEigenbasis H u E) :
    (Matrix.of fun x μ => u μ x) * (Matrix.of fun x μ => u μ x)ᴴ = 1 ∧ H.IsHermitian := by
  set W : Matrix ι ι ℂ := Matrix.of fun x μ => u μ x with hW
  have h1 : Wᴴ * W = 1 := by
    ext μ ν
    have := hu.1 μ ν
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hW, Matrix.of_apply, Matrix.one_apply]
    simp only [braket] at this
    rw [this]
    by_cases h : μ = ν <;> simp [h]
  have h2 : W * Wᴴ = 1 := mul_eq_one_comm.mp h1
  have h3 : H * W = W * Matrix.diagonal (fun μ => ((E μ : ℝ) : ℂ)) := by
    ext x μ
    have := congrFun (hu.2 μ) x
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, hW, Matrix.of_apply]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have h4 : H = W * Matrix.diagonal (fun μ => ((E μ : ℝ) : ℂ)) * Wᴴ := by
    rw [← h3, Matrix.mul_assoc, h2, Matrix.mul_one]
  refine ⟨h2, ?_⟩
  rw [h4, Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  congr 1
  funext i; simp

lemma S13_parseval (H : Matrix ι ι ℂ) (u : ι → ι → ℂ) (E : ι → ℝ) (hu : IsONEigenbasis H u E)
    (ψ : ι → ℂ) : ∑ μ, ‖braket (u μ) ψ‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  obtain ⟨h2, -⟩ := S13_basis H u E hu
  set W : Matrix ι ι ℂ := Matrix.of fun x μ => u μ x with hW
  have hb : ∀ μ, braket (u μ) ψ = (Wᴴ *ᵥ ψ) μ := by
    intro μ
    simp [braket, Matrix.mulVec, dotProduct, hW]
  have key : star (Wᴴ *ᵥ ψ) ⬝ᵥ (Wᴴ *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have : ((∑ μ, ‖braket (u μ) ψ‖ ^ 2 : ℝ) : ℂ) = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [dotProduct, Pi.star_apply] at key
    simp only [hb, ← Complex.conj_mul']
    simpa [mul_comm] using key
  exact_mod_cast this

lemma S13_trace_diag (B : Matrix ι ι ℂ) (u : ι → ι → ℂ) (ψ : ι → ℂ) :
    (B * diagState u ψ).trace = ∑ μ, ((‖braket (u μ) ψ‖ ^ 2 : ℝ) : ℂ) * expect (u μ) B := by
  unfold diagState
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, S13_trace_ketbra, smul_eq_mul]

lemma S13_diag_herm (u : ι → ι → ℂ) (ψ : ι → ℂ) : (diagState u ψ).IsHermitian := by
  unfold diagState
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.conjTranspose_smul]
  congr 1
  · simp
  · ext x y; simp [ketbra, mul_comm]
end C

lemma S13_ptrace_herm {S : Type*} [Fintype S] [DecidableEq S] (A : Finset S) (Y : Op S)
    (hY : Y.IsHermitian) : (ptrace A Y).IsHermitian := by
  ext a a'
  simp only [Matrix.conjTranspose_apply, ptrace, star_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact hY.apply _ _


section D
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma S15_traceNorm_sq (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    traceNorm X ^ 2 ≤ (Fintype.card ι : ℝ) * ((Xᴴ * X).trace).re := by
  set U := hX.eigenvectorUnitary with hU
  set l := hX.eigenvalues with hl
  have hXe := S13_spec X hX
  have hUU : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  have htr : ∀ d : ι → ℂ, ((U : Matrix ι ι ℂ) * Matrix.diagonal d * star (U : Matrix ι ι ℂ)).trace
      = ∑ i, d i := by
    intro d
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have h1 : traceNorm X = ∑ i, |l i| := by
    unfold traceNorm
    have hpsd : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
    have := S13_msqrt _ hpsd
    have habs2 := S13_conj_psd U (fun i => |l i|) (fun i => abs_nonneg _)
    rw [S13_unique _ _ this.1 habs2, htr, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [this.2, S13_conj_mul, hX.eq]
    conv_lhs => rw [hXe]
    rw [S13_conj_mul]
    congr 2
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
  have h2 : ((Xᴴ * X).trace).re = ∑ i, l i ^ 2 := by
    rw [hX.eq]
    conv_lhs => rw [hXe]
    rw [S13_conj_mul, htr]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
  rw [h1, h2]
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => |l i|)
  simpa [Finset.card_univ] using this
end D


section E
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma S9_rep (H : Matrix ι ι ℂ) (u : ι → ι → ℂ) (E : ι → ℝ) (hu : IsONEigenbasis H u E) :
    H = (Matrix.of fun x μ => u μ x) * Matrix.diagonal (fun μ => ((E μ : ℝ) : ℂ)) *
      (Matrix.of fun x μ => u μ x)ᴴ := by
  obtain ⟨h2, -⟩ := S13_basis H u E hu
  set W : Matrix ι ι ℂ := Matrix.of fun x μ => u μ x with hW
  have h3 : H * W = W * Matrix.diagonal (fun μ => ((E μ : ℝ) : ℂ)) := by
    ext x μ
    have := congrFun (hu.2 μ) x
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, hW, Matrix.of_apply]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  rw [← h3, Matrix.mul_assoc, h2, Matrix.mul_one]

lemma S9_evolve (H : Matrix ι ι ℂ) (u : ι → ι → ℂ) (E : ι → ℝ) (hu : IsONEigenbasis H u E)
    (t : ℝ) (ψ : ι → ℂ) :
    evolveVec H t ψ = fun x => ∑ μ, Complex.exp (-((t : ℂ) * Complex.I) * (E μ : ℂ)) *
      braket (u μ) ψ * u μ x := by
  obtain ⟨h2, -⟩ := S13_basis H u E hu
  set W : Matrix ι ι ℂ := Matrix.of fun x μ => u μ x with hW
  have hrep := S9_rep H u E hu
  rw [← hW] at hrep
  have hinv : W⁻¹ = Wᴴ := Matrix.inv_eq_right_inv h2
  have hunit : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr (Matrix.isUnit_det_of_right_inverse h2)
  have hs : (-((t : ℂ) * Complex.I)) • H =
      W * Matrix.diagonal (fun μ => -((t : ℂ) * Complex.I) * ((E μ : ℝ) : ℂ)) * W⁻¹ := by
    rw [hrep, hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hexp : evolution H t = W * Matrix.diagonal (fun μ => Complex.exp (-((t : ℂ) * Complex.I) * ((E μ : ℝ) : ℂ))) * Wᴴ := by
    unfold evolution
    rw [hs, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv]
    congr 2
    funext μ
    rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  unfold evolveVec
  rw [hexp]
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, hW, Matrix.of_apply,
    Matrix.conjTranspose_apply, braket, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro y _
  ring

end E


section F
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- phase -/
noncomputable def ph (E : Config S → ℝ) (t : ℝ) (μ : Config S) : ℂ :=
  Complex.exp (-((t : ℂ) * Complex.I) * (E μ : ℂ))

lemma ph_norm (E : Config S → ℝ) (t : ℝ) (μ : Config S) : ph E t μ * star (ph E t μ) = 1 := by
  unfold ph
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have : -((t : ℂ) * Complex.I) * (E μ : ℂ) + (starRingEnd ℂ) (-((t : ℂ) * Complex.I) * (E μ : ℂ)) = 0 := by
    simp [Complex.conj_ofReal]
  rw [this, Complex.exp_zero]

lemma sum_ite_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι) (f : ι → ℂ) :
    ∑ ν, (if μ = ν then 0 else f ν) = ∑ ν, f ν - f μ := by
  have : ∀ ν, f ν = (if μ = ν then 0 else f ν) + (if μ = ν then f ν else 0) := by
    intro ν; split_ifs <;> simp
  conv_rhs => rw [Finset.sum_congr rfl (fun ν _ => this ν)]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp

lemma S9_Y (H : Op S) (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E)
    (ψ : Vec S) (t : ℝ) (x y : Config S) :
    (ketbra (evolveVec H t ψ) - diagState u ψ) x y =
      ∑ μ, ∑ ν, (if μ = ν then 0 else ph E t μ * braket (u μ) ψ * star (ph E t ν * braket (u ν) ψ)) *
        (u μ x * star (u ν y)) := by
  have hk : ketbra (evolveVec H t ψ) x y = ∑ μ, ∑ ν, (ph E t μ * braket (u μ) ψ *
      star (ph E t ν * braket (u ν) ψ)) * (u μ x * star (u ν y)) := by
    unfold ketbra
    rw [S9_evolve H u E hu t ψ]
    simp only [star_sum, Finset.sum_mul_sum, star_mul]
    apply Finset.sum_congr rfl; intro μ _
    apply Finset.sum_congr rfl; intro ν _
    unfold ph; ring
  have hd : diagState u ψ x y = ∑ μ, (ph E t μ * braket (u μ) ψ * star (ph E t μ * braket (u μ) ψ)) *
      (u μ x * star (u μ y)) := by
    unfold diagState
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl; intro μ _
    rw [Matrix.smul_apply, smul_eq_mul]
    unfold ketbra
    congr 1
    rw [star_mul, show ph E t μ * braket (u μ) ψ * (star (braket (u μ) ψ) * star (ph E t μ)) =
      (ph E t μ * star (ph E t μ)) * (braket (u μ) ψ * star (braket (u μ) ψ)) by ring, ph_norm, one_mul]
    rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
  rw [Matrix.sub_apply, hk, hd, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro μ _
  have : ∀ ν, (if μ = ν then 0 else ph E t μ * braket (u μ) ψ * star (ph E t ν * braket (u ν) ψ)) *
      (u μ x * star (u ν y)) = (if μ = ν then 0 else ph E t μ * braket (u μ) ψ *
        star (ph E t ν * braket (u ν) ψ) * (u μ x * star (u ν y))) := by
    intro ν; split_ifs <;> simp
  simp only [this]
  rw [sum_ite_ne]

noncomputable def KK (A : Finset S) (u : Config S → Config S → ℂ) (μ ν : Config S) (a a' : Config A) : ℂ :=
  ∑ e : Config ↥(Aᶜ : Finset S), u μ (glue A a e) * star (u ν (glue A a' e))

lemma S9_X (H : Op S) (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E)
    (ψ : Vec S) (A : Finset S) (t : ℝ) (a a' : Config A) :
    ptrace A (ketbra (evolveVec H t ψ) - diagState u ψ) a a' =
      ∑ μ, ∑ ν, (if μ = ν then 0 else ph E t μ * braket (u μ) ψ * star (ph E t ν * braket (u ν) ψ)) *
        KK A u μ ν a a' := by
  unfold ptrace KK
  simp only [S9_Y H u E hu ψ t, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro μ _
  rw [Finset.sum_comm]


noncomputable def zz (u : Config S → Config S → ℂ) (ψ : Vec S) (μ ν : Config S) : ℂ :=
  if μ = ν then 0 else braket (u μ) ψ * star (braket (u ν) ψ)

noncomputable def ww (A : Finset S) (u : Config S → Config S → ℂ) (ψ : Vec S) (a a' : Config A)
    (μ ν μ' ν' : Config S) : ℂ :=
  zz u ψ μ ν * star (zz u ψ μ' ν') * KK A u μ ν a a' * star (KK A u μ' ν' a a')

def OM (E : Config S → ℝ) (μ ν μ' ν' : Config S) : ℝ := E μ - E ν - E μ' + E ν'

lemma S9_coef (E : Config S → ℝ) (u : Config S → Config S → ℂ) (ψ : Vec S) (t : ℝ) (μ ν : Config S) :
    (if μ = ν then 0 else ph E t μ * braket (u μ) ψ * star (ph E t ν * braket (u ν) ψ)) =
      zz u ψ μ ν * (ph E t μ * star (ph E t ν)) := by
  unfold zz; split_ifs <;> simp [star_mul]; ring

lemma S9_phase (E : Config S → ℝ) (t : ℝ) (μ ν μ' ν' : Config S) :
    ph E t μ * star (ph E t ν) * (star (ph E t μ') * ph E t ν') =
      Complex.exp (-((t : ℂ) * Complex.I) * ((OM E μ ν μ' ν' : ℝ) : ℂ)) := by
  unfold ph OM
  simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [Complex.conj_ofReal]
  push_cast; ring

lemma S9_f (H : Op S) (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E)
    (ψ : Vec S) (A : Finset S) (t : ℝ) :
    ∑ a, ∑ a', ‖ptrace A (ketbra (evolveVec H t ψ) - diagState u ψ) a a'‖ ^ 2 =
      ∑ a, ∑ a', ∑ μ, ∑ ν, ∑ μ', ∑ ν',
        (ww A u ψ a a' μ ν μ' ν' * Complex.exp (-((t : ℂ) * Complex.I) * ((OM E μ ν μ' ν' : ℝ) : ℂ))).re := by
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro a' _
  rw [S9_X H u E hu ψ A t a a']
  set X := ∑ μ, ∑ ν, (if μ = ν then 0 else ph E t μ * braket (u μ) ψ * star (ph E t ν * braket (u ν) ψ)) *
        KK A u μ ν a a' with hX
  have hn : ‖X‖ ^ 2 = (X * star X).re := by
    rw [Complex.star_def, Complex.mul_conj']; norm_cast
  rw [hn, hX]
  simp only [S9_coef, star_sum, Finset.sum_mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro μ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ν _
  apply Finset.sum_congr rfl; intro μ' _
  apply Finset.sum_congr rfl; intro ν' _
  congr 1
  rw [← S9_phase E t μ ν μ' ν']
  unfold ww
  simp only [star_mul, star_star]
  ring

end F


lemma osc_cont (w : ℂ) (Ω : ℝ) : Continuous (fun t : ℝ => (w * Complex.exp (-((t : ℂ) * Complex.I) * (Ω : ℂ))).re) := by
  fun_prop

lemma norm_osc (Ω t : ℝ) : ‖Complex.exp (-((t : ℂ) * Complex.I) * (Ω : ℂ))‖ = 1 := by
  rw [show -((t : ℂ) * Complex.I) * (Ω : ℂ) = ((-(t * Ω) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma int_term (w : ℂ) (Ω : ℝ) (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T, (w * Complex.exp (-((t : ℂ) * Complex.I) * (Ω : ℂ))).re ≤
      (if Ω = 0 then T * w.re else 2 * ‖w‖ / |Ω|) := by
  split_ifs with hΩ
  · subst hΩ
    simp
  · set F : ℝ → ℝ := fun t => (w * Complex.exp (-((t : ℂ) * Complex.I) * (Ω : ℂ)) / (-(Complex.I * Ω))).re
      with hF
    have hc : (-(Complex.I * (Ω : ℂ))) ≠ 0 := by
      simp [hΩ, Complex.I_ne_zero]
    have hd : ∀ t : ℝ, HasDerivAt F ((w * Complex.exp (-((t : ℂ) * Complex.I) * (Ω : ℂ))).re) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => -((s : ℂ) * Complex.I) * (Ω : ℂ)) (-(Complex.I * Ω)) t := by
        have := ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).neg.mul_const (Ω : ℂ)
        exact this.congr_deriv (by simp)
      have h2 := ((h1.cexp).const_mul w).div_const (-(Complex.I * Ω))
      have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2
      refine h3.congr_deriv ?_
      simp only [Complex.reCLM_apply]
      congr 1
      field_simp
    have hint : ∫ t in (0:ℝ)..T, (w * Complex.exp (-((t : ℂ) * Complex.I) * (Ω : ℂ))).re = F T - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((osc_cont w Ω).intervalIntegrable _ _)
    rw [hint]
    have hb : ∀ t, |F t| ≤ ‖w‖ / |Ω| := by
      intro t
      simp only [hF]
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_div, norm_mul, norm_osc, mul_one, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    have h1 := hb T
    have h2 := hb 0
    have := abs_le.mp h1
    have := abs_le.mp h2
    have e : 2 * ‖w‖ / |Ω| = ‖w‖ / |Ω| + ‖w‖ / |Ω| := by ring
    linarith


lemma int_sum_le {κ : Type*} [Fintype κ] (T : ℝ) (g : κ → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (b : κ → ℝ) (h : ∀ i, ∫ t in (0:ℝ)..T, g i t ≤ b i) :
    ∫ t in (0:ℝ)..T, ∑ i, g i t ≤ ∑ i, b i := by
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hg i).intervalIntegrable _ _)]
  exact Finset.sum_le_sum (fun i _ => h i)

section G
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma S9_int (A : Finset S) (u : Config S → Config S → ℂ) (E : Config S → ℝ) (ψ : Vec S)
    (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T, (∑ a, ∑ a', ∑ μ, ∑ ν, ∑ μ', ∑ ν',
        (ww A u ψ a a' μ ν μ' ν' * Complex.exp (-((t : ℂ) * Complex.I) * ((OM E μ ν μ' ν' : ℝ) : ℂ))).re) ≤
      T * (∑ a, ∑ a', ∑ μ, ∑ ν, ∑ μ', ∑ ν',
        (if OM E μ ν μ' ν' = 0 then (ww A u ψ a a' μ ν μ' ν').re else 0)) +
      (∑ a, ∑ a', ∑ μ, ∑ ν, ∑ μ', ∑ ν',
        (if OM E μ ν μ' ν' = 0 then 0 else 2 * ‖ww A u ψ a a' μ ν μ' ν'‖ / |OM E μ ν μ' ν'|)) := by
  have hb : ∀ a a' μ ν μ' ν', (if OM E μ ν μ' ν' = 0 then T * (ww A u ψ a a' μ ν μ' ν').re
      else 2 * ‖ww A u ψ a a' μ ν μ' ν'‖ / |OM E μ ν μ' ν'|) =
      T * (if OM E μ ν μ' ν' = 0 then (ww A u ψ a a' μ ν μ' ν').re else 0) +
      (if OM E μ ν μ' ν' = 0 then 0 else 2 * ‖ww A u ψ a a' μ ν μ' ν'‖ / |OM E μ ν μ' ν'|) := by
    intro a a' μ ν μ' ν'; split_ifs <;> ring
  have key : ∫ t in (0:ℝ)..T, (∑ a, ∑ a', ∑ μ, ∑ ν, ∑ μ', ∑ ν',
        (ww A u ψ a a' μ ν μ' ν' * Complex.exp (-((t : ℂ) * Complex.I) * ((OM E μ ν μ' ν' : ℝ) : ℂ))).re) ≤
      ∑ a, ∑ a', ∑ μ, ∑ ν, ∑ μ', ∑ ν', (if OM E μ ν μ' ν' = 0 then T * (ww A u ψ a a' μ ν μ' ν').re
        else 2 * ‖ww A u ψ a a' μ ν μ' ν'‖ / |OM E μ ν μ' ν'|) := by
    apply int_sum_le; · intro a; fun_prop
    intro a; apply int_sum_le; · intro a'; fun_prop
    intro a'; apply int_sum_le; · intro μ; fun_prop
    intro μ; apply int_sum_le; · intro ν; fun_prop
    intro ν; apply int_sum_le; · intro μ'; fun_prop
    intro μ'; apply int_sum_le; · intro ν'; fun_prop
    intro ν'; exact int_term _ _ T hT
  refine key.trans (le_of_eq ?_)
  simp only [hb, Finset.sum_add_distrib, Finset.mul_sum]


lemma S9_nores (E : Config S → ℝ) (hgap : NoResonance 2 E) (μ ν μ' ν' : Config S) (h2 : μ' ≠ ν')
    (h : OM E μ ν μ' ν' = 0) : μ' = μ ∧ ν' = ν := by
  unfold OM at h
  obtain ⟨σ, hσ⟩ := (hgap ![μ, ν'] ![μ', ν]).mp (by simp [Fin.sum_univ_two]; linarith)
  have e0 := congrFun hσ 0
  have e1 := congrFun hσ 1
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hcases (σ 0) with h0 | h0
  · have h1 : σ 1 = 1 := by
      rcases hcases (σ 1) with h1 | h1
      · exfalso; have := σ.injective (h1.trans h0.symm); exact absurd this (by decide)
      · exact h1
    rw [h0] at e0; rw [h1] at e1
    simp at e0 e1
    exact ⟨e0, e1.symm⟩
  · rw [h0] at e0
    simp at e0
    exact absurd e0 h2


lemma S9_inner (A : Finset S) (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hgap : NoResonance 2 E)
    (ψ : Vec S) (a a' : Config A) (μ ν : Config S) :
    ∑ μ', ∑ ν', (if OM E μ ν μ' ν' = 0 then (ww A u ψ a a' μ ν μ' ν').re else 0) =
      (ww A u ψ a a' μ ν μ ν).re := by
  have hterm : ∀ μ' ν', (if OM E μ ν μ' ν' = 0 then (ww A u ψ a a' μ ν μ' ν').re else 0) =
      (if μ' = μ ∧ ν' = ν then (ww A u ψ a a' μ ν μ ν).re else 0) := by
    intro μ' ν'
    by_cases hc : μ' = μ ∧ ν' = ν
    · obtain ⟨h1, h2⟩ := hc
      subst h1; subst h2
      have : OM E μ' ν' μ' ν' = 0 := by unfold OM; ring
      simp [this]
    · rw [if_neg hc]
      split_ifs with hOM
      · by_cases hmn : μ' = ν'
        · have : zz u ψ μ' ν' = 0 := by unfold zz; simp [hmn]
          simp [ww, this]
        · exact absurd (S9_nores E hgap μ ν μ' ν' hmn hOM) hc
      · rfl
  simp only [hterm, ite_and]
  simp [Finset.sum_ite_eq']

lemma S9_ww_diag (A : Finset S) (u : Config S → Config S → ℂ) (ψ : Vec S) (a a' : Config A)
    (μ ν : Config S) :
    (ww A u ψ a a' μ ν μ ν).re ≤ ‖braket (u μ) ψ‖ ^ 2 * ‖braket (u ν) ψ‖ ^ 2 * ‖KK A u μ ν a a'‖ ^ 2 := by
  have e : ww A u ψ a a' μ ν μ ν = ((‖zz u ψ μ ν‖ ^ 2 * ‖KK A u μ ν a a'‖ ^ 2 : ℝ) : ℂ) := by
    unfold ww
    rw [show zz u ψ μ ν * star (zz u ψ μ ν) * KK A u μ ν a a' * star (KK A u μ ν a a') =
      (zz u ψ μ ν * star (zz u ψ μ ν)) * (KK A u μ ν a a' * star (KK A u μ ν a a')) by ring]
    rw [Complex.star_def, Complex.mul_conj', Complex.mul_conj']
    push_cast; ring
  rw [e, Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold zz
  split_ifs
  · simp; positivity
  · rw [norm_mul, norm_star, mul_pow]

lemma S9_F0_le (A : Finset S) (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hgap : NoResonance 2 E)
    (ψ : Vec S) :
    ∑ a, ∑ a', ∑ μ, ∑ ν, ∑ μ', ∑ ν',
        (if OM E μ ν μ' ν' = 0 then (ww A u ψ a a' μ ν μ' ν').re else 0) ≤
      ∑ a : Config A, ∑ a' : Config A, ∑ μ, ∑ ν,
        ‖braket (u μ) ψ‖ ^ 2 * ‖braket (u ν) ψ‖ ^ 2 * ‖KK A u μ ν a a'‖ ^ 2 := by
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro a' _
  apply Finset.sum_le_sum; intro μ _
  apply Finset.sum_le_sum; intro ν _
  rw [S9_inner A u E hgap ψ a a' μ ν]
  exact S9_ww_diag A u ψ a a' μ ν


end G

section R
variable {α β γ δ ε ζ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]

lemma pull2 {M : Type*} [AddCommMonoid M] (F : α → β → γ → M) :
    ∑ x, ∑ e, ∑ g, F x e g = ∑ e, ∑ g, ∑ x, F x e g := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_comm]

lemma reorder6 {M : Type*} [AddCommMonoid M] (f : α → β → γ → δ → ε → ζ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ e, ∑ g, ∑ a, ∑ c, ∑ b, ∑ d, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ a, ∑ b, ∑ c, ∑ e, ∑ g, ∑ d, f a b c d e g := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    exact pull2 (fun d e g => f a b c d e g)
  have h2 : ∑ a, ∑ b, ∑ c, ∑ e, ∑ g, ∑ d, f a b c d e g = ∑ a, ∑ b, ∑ e, ∑ g, ∑ c, ∑ d, f a b c d e g := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    exact pull2 (fun c e g => ∑ d, f a b c d e g)
  have h3 : ∑ a, ∑ b, ∑ e, ∑ g, ∑ c, ∑ d, f a b c d e g = ∑ a, ∑ e, ∑ g, ∑ b, ∑ c, ∑ d, f a b c d e g := by
    apply Finset.sum_congr rfl; intro a _
    exact pull2 (fun b e g => ∑ c, ∑ d, f a b c d e g)
  have h4 : ∑ a, ∑ e, ∑ g, ∑ b, ∑ c, ∑ d, f a b c d e g = ∑ e, ∑ g, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e g :=
    pull2 (fun a e g => ∑ b, ∑ c, ∑ d, f a b c d e g)
  have h5 : ∑ e, ∑ g, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e g = ∑ e, ∑ g, ∑ a, ∑ c, ∑ b, ∑ d, f a b c d e g := by
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro g _
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
  rw [h1, h2, h3, h4, h5]

end R

section H
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- swap trick -/
lemma S9_swap (A : Finset S) (u : Config S → Config S → ℂ) (p : Config S → ℝ) :
    ∑ a : Config A, ∑ a' : Config A, ∑ μ, ∑ ν, p μ * p ν * ‖KK A u μ ν a a'‖ ^ 2 =
      ∑ e : Config ↥(Aᶜ : Finset S), ∑ e' : Config ↥(Aᶜ : Finset S),
        ‖∑ a : Config A, ∑ μ, (p μ : ℂ) * (u μ (glue A a e) * star (u μ (glue A a e')))‖ ^ 2 := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z; rw [Complex.star_def, Complex.mul_conj']; norm_cast
  -- LHS as real part of a 6-fold sum
  have hL : ∀ a a' μ ν, p μ * p ν * ‖KK A u μ ν a a'‖ ^ 2 =
      (∑ e : Config ↥(Aᶜ : Finset S), ∑ e' : Config ↥(Aᶜ : Finset S),
        ((p μ : ℂ) * (u μ (glue A a e) * star (u μ (glue A a e')))) *
          ((p ν : ℂ) * (star (u ν (glue A a' e)) * u ν (glue A a' e')))).re := by
    intro a a' μ ν
    rw [hn]
    unfold KK
    rw [star_sum, Finset.sum_mul_sum, ← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e' _
    rw [star_mul, star_star]; push_cast; ring
  have hR : ∀ e e', ‖∑ a : Config A, ∑ μ, (p μ : ℂ) * (u μ (glue A a e) * star (u μ (glue A a e')))‖ ^ 2 =
      (∑ a : Config A, ∑ μ, ∑ a' : Config A, ∑ ν,
        ((p μ : ℂ) * (u μ (glue A a e) * star (u μ (glue A a e')))) *
          ((p ν : ℂ) * (star (u ν (glue A a' e)) * u ν (glue A a' e')))).re := by
    intro e e'
    rw [hn]
    congr 1
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro μ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a' _
    rw [star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ν _
    have hpr : star ((p ν : ℝ) : ℂ) = ((p ν : ℝ) : ℂ) := by simp
    rw [star_mul, star_mul, star_star, hpr]
    ring
  simp only [hL, hR, ← Complex.re_sum]
  congr 1
  exact reorder6 (fun a a' μ ν e e' => ((p μ : ℂ) * (u μ (glue A a e) * star (u μ (glue A a e')))) *
          ((p ν : ℂ) * (star (u ν (glue A a' e)) * u ν (glue A a' e'))))


lemma S9_CS {κ : Type*} [Fintype κ] (w : κ → ℂ) :
    ‖∑ a, w a‖ ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ a, ‖w a‖ ^ 2 := by
  have h1 : ‖∑ a, w a‖ ≤ ∑ a, ‖w a‖ := norm_sum_le _ _
  have h2 : (∑ a, ‖w a‖) ^ 2 ≤ (Finset.univ.card : ℝ) * ∑ a, ‖w a‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_univ] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

lemma S9_tot (u : Config S → Config S → ℂ) (horth : ∀ μ ν, braket (u μ) (u ν) = if μ = ν then 1 else 0)
    (p : Config S → ℝ) :
    ∑ x, ∑ y, ‖∑ μ, (p μ : ℂ) * (u μ x * star (u μ y))‖ ^ 2 = ∑ μ, p μ ^ 2 := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z; rw [Complex.star_def, Complex.mul_conj']; norm_cast
  have hpr : ∀ ν, star ((p ν : ℝ) : ℂ) = ((p ν : ℝ) : ℂ) := by intro ν; simp
  have h1 : ∀ x y, ‖∑ μ, (p μ : ℂ) * (u μ x * star (u μ y))‖ ^ 2 =
      (∑ μ, ∑ ν, ((p μ : ℂ) * (p ν : ℂ)) * ((u μ x * star (u ν x)) * (star (u μ y) * u ν y))).re := by
    intro x y
    rw [hn, star_sum, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro μ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ν _
    rw [star_mul, star_mul, star_star, hpr]; ring
  simp only [h1, ← Complex.re_sum]
  have h2 : ∑ x, ∑ y, ∑ μ, ∑ ν, ((p μ : ℂ) * (p ν : ℂ)) * ((u μ x * star (u ν x)) * (star (u μ y) * u ν y)) =
      ∑ μ, ∑ ν, ((p μ : ℂ) * (p ν : ℂ)) * ((∑ x, u μ x * star (u ν x)) * (∑ y, star (u μ y) * u ν y)) := by
    have r1 : ∑ x, ∑ y, ∑ μ, ∑ ν, ((p μ : ℂ) * (p ν : ℂ)) * ((u μ x * star (u ν x)) * (star (u μ y) * u ν y)) =
        ∑ x, ∑ μ, ∑ ν, ∑ y, ((p μ : ℂ) * (p ν : ℂ)) * ((u μ x * star (u ν x)) * (star (u μ y) * u ν y)) := by
      apply Finset.sum_congr rfl; intro x _
      exact pull2 (fun y μ ν => ((p μ : ℂ) * (p ν : ℂ)) * ((u μ x * star (u ν x)) * (star (u μ y) * u ν y)))
    rw [r1, pull2 (fun x μ ν => ∑ y, ((p μ : ℂ) * (p ν : ℂ)) * ((u μ x * star (u ν x)) * (star (u μ y) * u ν y)))]
    apply Finset.sum_congr rfl; intro μ _
    apply Finset.sum_congr rfl; intro ν _
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
  rw [h2]
  have h3 : ∀ μ ν, (∑ x, u μ x * star (u ν x)) * (∑ y, star (u μ y) * u ν y) = if μ = ν then 1 else 0 := by
    intro μ ν
    have e1 : (∑ x, u μ x * star (u ν x)) = braket (u ν) (u μ) := by
      unfold braket; apply Finset.sum_congr rfl; intro x _; ring
    have e2 : (∑ y, star (u μ y) * u ν y) = braket (u μ) (u ν) := rfl
    rw [e1, e2, horth, horth]
    by_cases h : μ = ν
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro μ _
  rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring


lemma S9_sub (A : Finset S) (om : Config S → Config S → ℂ) :
    ∑ e : Config ↥(Aᶜ : Finset S), ∑ e' : Config ↥(Aᶜ : Finset S), ∑ a : Config A,
      ‖om (glue A a e) (glue A a e')‖ ^ 2 ≤ ∑ x, ∑ y, ‖om x y‖ ^ 2 := by
  rw [S13_sum_glue A (fun x => ∑ y, ‖om x y‖ ^ 2)]
  simp only [S13_sum_glue A (fun y => ‖om _ y‖ ^ 2)]
  rw [← pull2 (fun a e e' => ‖om (glue A a e) (glue A a e')‖ ^ 2)]
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro e _
  have := Finset.single_le_sum (f := fun a' : Config A => ∑ e' : Config ↥(Aᶜ : Finset S),
    ‖om (glue A a e) (glue A a' e')‖ ^ 2) (fun a' _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (Finset.mem_univ a)
  exact this

lemma S9_G (A : Finset S) (u : Config S → Config S → ℂ)
    (horth : ∀ μ ν, braket (u μ) (u ν) = if μ = ν then 1 else 0) (p : Config S → ℝ) :
    ∑ a : Config A, ∑ a' : Config A, ∑ μ, ∑ ν, p μ * p ν * ‖KK A u μ ν a a'‖ ^ 2 ≤
      (Fintype.card (Config A) : ℝ) * ∑ μ, p μ ^ 2 := by
  rw [S9_swap A u p, ← S9_tot u horth p]
  set om : Config S → Config S → ℂ := fun x y => ∑ μ, (p μ : ℂ) * (u μ x * star (u μ y)) with hom
  have h1 : ∀ e e', ‖∑ a : Config A, ∑ μ, (p μ : ℂ) * (u μ (glue A a e) * star (u μ (glue A a e')))‖ ^ 2 ≤
      (Fintype.card (Config A) : ℝ) * ∑ a : Config A, ‖om (glue A a e) (glue A a e')‖ ^ 2 := by
    intro e e'
    exact S9_CS (fun a => om (glue A a e) (glue A a e'))
  calc ∑ e : Config ↥(Aᶜ : Finset S), ∑ e' : Config ↥(Aᶜ : Finset S),
        ‖∑ a : Config A, ∑ μ, (p μ : ℂ) * (u μ (glue A a e) * star (u μ (glue A a e')))‖ ^ 2
      ≤ ∑ e : Config ↥(Aᶜ : Finset S), ∑ e' : Config ↥(Aᶜ : Finset S),
        (Fintype.card (Config A) : ℝ) * ∑ a : Config A, ‖om (glue A a e) (glue A a e')‖ ^ 2 :=
        Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun e' _ => h1 e e'))
    _ = (Fintype.card (Config A) : ℝ) * ∑ e : Config ↥(Aᶜ : Finset S), ∑ e' : Config ↥(Aᶜ : Finset S),
        ∑ a : Config A, ‖om (glue A a e) (glue A a e')‖ ^ 2 := by
        simp only [Finset.mul_sum]
    _ ≤ (Fintype.card (Config A) : ℝ) * ∑ x, ∑ y, ‖om x y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (S9_sub A om) (by positivity)


lemma ketbra_herm {ι : Type*} (φ : ι → ℂ) : (ketbra φ).IsHermitian := by
  ext x y
  simp [ketbra, Matrix.conjTranspose_apply, mul_comm]

lemma frob_re {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) :
    ((Xᴴ * X).trace).re = ∑ a, ∑ a', ‖X a a'‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro a' _
  rw [Complex.star_def, mul_comm, Complex.mul_conj']; norm_cast

end H

open MeasureTheory Filter in
theorem solution {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (hgap : NoResonance 2 E)
    (ψ : Vec S) (hψ : IsUnitVec ψ) (γ : ℝ)
    (hdisp : (2 : ℝ) ^ (γ * (Fintype.card S : ℝ)) ≤ effDim u ψ)
    (A : Finset S) (ε : ℝ) (hε : 0 < ε) :
    TimeFracLimsupLE
      (fun t => ε ≤ traceNorm (ptrace A (ketbra (evolveVec H t ψ) - diagState u ψ)))
      ((ε ^ 2)⁻¹ * (2 : ℝ) ^ (-γ * (Fintype.card S : ℝ) + 2 * A.card)) := by
  set d : ℝ := (Fintype.card (Config A) : ℝ) with hd
  have hdA : d = (2 : ℝ) ^ A.card := by
    rw [hd]; simp [Fintype.card_fun, Fintype.card_coe]
  have hdpos : 0 < d := by rw [hdA]; positivity
  set p : Config S → ℝ := fun μ => ‖braket (u μ) ψ‖ ^ 2 with hp
  set P2 := ∑ μ, p μ ^ 2 with hP2
  set f : ℝ → ℝ := fun t => ∑ a, ∑ a', ‖ptrace A (ketbra (evolveVec H t ψ) - diagState u ψ) a a'‖ ^ 2
    with hf
  set F0 := ∑ a, ∑ a', ∑ μ, ∑ ν, ∑ μ', ∑ ν',
        (if OM E μ ν μ' ν' = 0 then (ww A u ψ a a' μ ν μ' ν').re else 0) with hF0
  set R0 := ∑ a, ∑ a', ∑ μ, ∑ ν, ∑ μ', ∑ ν',
        (if OM E μ ν μ' ν' = 0 then 0 else 2 * ‖ww A u ψ a a' μ ν μ' ν'‖ / |OM E μ ν μ' ν'|) with hR0
  -- f is a trigonometric sum
  have hfeq : f = fun t : ℝ => ∑ a, ∑ a', ∑ μ, ∑ ν, ∑ μ', ∑ ν',
        (ww A u ψ a a' μ ν μ' ν' * Complex.exp (-((t : ℂ) * Complex.I) * ((OM E μ ν μ' ν' : ℝ) : ℂ))).re := by
    funext t; exact S9_f H u E hu ψ A t
  have hfc : Continuous f := by rw [hfeq]; fun_prop
  have hfnn : ∀ t, 0 ≤ f t := fun t => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  -- integral bound
  have hint : ∀ T, 0 ≤ T → ∫ t in (0:ℝ)..T, f t ≤ T * F0 + R0 := by
    intro T hT
    rw [hfeq]; exact S9_int A u E ψ T hT
  -- F0 ≤ d * P2
  have horth : ∀ μ ν, braket (u μ) (u ν) = if μ = ν then 1 else 0 := by
    intro μ ν; convert hu.1 μ ν
  have hF0le : F0 ≤ d * P2 := (S9_F0_le A u E hgap ψ).trans (S9_G A u horth p)
  -- P2 ≤ 2^(-γ n)
  have hpsum : ∑ μ, p μ = 1 := by
    rw [hp]; simp only
    rw [S13_parseval H u E hu ψ]; exact hψ
  have hP2pos : 0 < P2 := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ μ, p μ = 0 := by
      intro μ
      have h1 : P2 = 0 := le_antisymm hcon (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (p i))).mp h1 μ (Finset.mem_univ μ)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    rw [Finset.sum_eq_zero (fun μ _ => hz μ)] at hpsum
    norm_num at hpsum
  have heff : effDim u ψ = 1 / P2 := by
    unfold effDim; rw [hP2]; congr 1
    apply Finset.sum_congr rfl; intro μ _; rw [hp]; ring
  have hP2le : P2 ≤ (2 : ℝ) ^ (-γ * (Fintype.card S : ℝ)) := by
    rw [heff] at hdisp
    have h2 : (0:ℝ) < (2 : ℝ) ^ (γ * (Fintype.card S : ℝ)) := by positivity
    rw [le_div_iff₀ hP2pos] at hdisp
    rw [show -γ * (Fintype.card S : ℝ) = -(γ * (Fintype.card S : ℝ)) by ring, Real.rpow_neg (by norm_num)]
    rw [le_inv_comm₀ hP2pos h2]
    rw [inv_eq_one_div, le_div_iff₀ hP2pos]; linarith
  have hb : d * (d * P2) / ε ^ 2 ≤ (ε ^ 2)⁻¹ * (2 : ℝ) ^ (-γ * (Fintype.card S : ℝ) + 2 * A.card) := by
    rw [Real.rpow_add (by norm_num), hdA]
    have : (2 : ℝ) ^ (2 * (A.card : ℝ)) = (2 : ℝ) ^ A.card * (2 : ℝ) ^ A.card := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; ring_nf
    rw [this]
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h2 : 0 ≤ (2 : ℝ) ^ A.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hP2le (mul_nonneg h2 h2)]
  -- Markov bound for timeFrac
  have hmarkov : ∀ T, 0 < T → timeFrac (fun t => ε ≤ traceNorm (ptrace A (ketbra (evolveVec H t ψ) - diagState u ψ))) T
      ≤ d / ε ^ 2 * ((∫ t in (0:ℝ)..T, f t) / T) := by
    intro T hT
    unfold timeFrac
    set c := ε ^ 2 / d with hc
    have hcpos : 0 < c := by positivity
    have hsub : {t : ℝ | t ∈ Set.Icc 0 T ∧ ε ≤ traceNorm (ptrace A (ketbra (evolveVec H t ψ) - diagState u ψ))} ⊆
        {t | c ≤ f t} ∩ Set.Icc 0 T := by
      rintro t ⟨ht, hP⟩
      refine ⟨?_, ht⟩
      have hX := S13_ptrace_herm A (ketbra (evolveVec H t ψ) - diagState u ψ)
        ((ketbra_herm (evolveVec H t ψ)).sub (S13_diag_herm u ψ))
      have h1 := S15_traceNorm_sq _ hX
      rw [frob_re] at h1
      have h2 : ε ^ 2 ≤ traceNorm (ptrace A (ketbra (evolveVec H t ψ) - diagState u ψ)) ^ 2 :=
        pow_le_pow_left₀ hε.le hP 2
      show ε ^ 2 / d ≤ f t
      rw [div_le_iff₀ hdpos]
      have : (Fintype.card (Config ↥A) : ℝ) = d := rfl
      rw [this] at h1
      simp only [hf]; nlinarith
    have hmeas : MeasurableSet {t : ℝ | c ≤ f t} := measurableSet_le measurable_const hfc.measurable
    have hM := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Set.Icc 0 T))
      (Filter.Eventually.of_forall hfnn) (hfc.integrableOn_Icc) c
    rw [measureReal_def, Measure.restrict_apply hmeas] at hM
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le] at hM
    have hfin : volume ({t | c ≤ f t} ∩ Set.Icc 0 T) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_right)
    have hmono := ENNReal.toReal_mono hfin (measure_mono hsub)
    have h3 : (volume ({t | c ≤ f t} ∩ Set.Icc 0 T)).toReal ≤ (∫ t in (0:ℝ)..T, f t) / c := by
      rw [le_div_iff₀ hcpos]; linarith
    calc (volume {t : ℝ | t ∈ Set.Icc 0 T ∧ ε ≤ traceNorm (ptrace A (ketbra (evolveVec H t ψ) - diagState u ψ))}).toReal / T
        ≤ ((∫ t in (0:ℝ)..T, f t) / c) / T := by
          apply div_le_div_of_nonneg_right (hmono.trans h3) hT.le
      _ = d / ε ^ 2 * ((∫ t in (0:ℝ)..T, f t) / T) := by
          rw [hc]; field_simp
  -- conclude
  intro b' hb'
  set B := (ε ^ 2)⁻¹ * (2 : ℝ) ^ (-γ * (Fintype.card S : ℝ) + 2 * A.card) with hB
  have hgap' : 0 < b' - B := by linarith
  filter_upwards [Filter.eventually_ge_atTop (max 1 (d / ε ^ 2 * |R0| / (b' - B)))] with T hT
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hTpos : 0 < T := by linarith
  have hT2 : d / ε ^ 2 * |R0| / (b' - B) ≤ T := le_trans (le_max_right _ _) hT
  have h1 := hmarkov T hTpos
  have h2 := hint T hTpos.le
  have hk : 0 ≤ d / ε ^ 2 := by positivity
  have h3 : (∫ t in (0:ℝ)..T, f t) / T ≤ d * P2 + |R0| / T := by
    rw [div_le_iff₀ hTpos]
    have : (d * P2 + |R0| / T) * T = T * (d * P2) + |R0| := by field_simp
    rw [this]
    nlinarith [le_abs_self R0, mul_le_mul_of_nonneg_left hF0le hTpos.le]
  have h4 : d / ε ^ 2 * |R0| / T ≤ b' - B := by
    rw [div_le_iff₀ hTpos]
    rw [div_le_iff₀ hgap'] at hT2
    linarith
  calc timeFrac _ T ≤ d / ε ^ 2 * ((∫ t in (0:ℝ)..T, f t) / T) := h1
    _ ≤ d / ε ^ 2 * (d * P2 + |R0| / T) := mul_le_mul_of_nonneg_left h3 hk
    _ = d * (d * P2) / ε ^ 2 + d / ε ^ 2 * |R0| / T := by ring
    _ ≤ B + (b' - B) := add_le_add hb h4
    _ = b' := by ring
