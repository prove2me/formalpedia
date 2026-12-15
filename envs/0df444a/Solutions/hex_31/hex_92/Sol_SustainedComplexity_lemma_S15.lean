-- Prove2me | solution 1 for SustainedComplexity.lemma_S15
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:07:17.295846+00:00
-- url     : https://prove2.me/submissions/f4d58dc1-3040-4e15-8e95-e8b49f6bfdab

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
import Definitions.hex_bb.hex_bd.Def_SustainedComplexity_Thermalization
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

lemma S13_gibbs (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (β : ℝ) :
    (gibbs β H).PosSemidef ∧ ((gibbs β H).trace).re ≤ 1 := by
  set M : Matrix ι ι ℂ := (-(β : ℂ)) • H with hM
  have hMh : ((1 / 2 : ℂ) • M).IsHermitian := by
    rw [hM, smul_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq]
    congr 1
    simp
  have hsplit : NormedSpace.exp M =
      (NormedSpace.exp ((1 / 2 : ℂ) • M))ᴴ * NormedSpace.exp ((1 / 2 : ℂ) • M) := by
    rw [(Matrix.IsHermitian.exp hMh).eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    congr 1
    rw [← add_smul]; norm_num
  have hpsd : (NormedSpace.exp M).PosSemidef := by
    rw [hsplit]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have htr := hpsd.trace_nonneg
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ (NormedSpace.exp M).trace = (r : ℂ) := by
    rw [Complex.nonneg_iff] at htr
    exact ⟨_, htr.1, Complex.ext rfl (by simpa using htr.2.symm)⟩
  have hg : gibbs β H = ((r⁻¹ : ℝ) : ℂ) • NormedSpace.exp M := by
    unfold gibbs; rw [← hM, hr, Complex.ofReal_inv]
  refine ⟨?_, ?_⟩
  · rw [hg]
    exact hpsd.smul (by exact_mod_cast inv_nonneg.mpr hr0)
  · rw [hg, Matrix.trace_smul, hr, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    by_cases h : r = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]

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

section Pauli
variable {T : Type*} [Fintype T] [DecidableEq T]

lemma S15_pauli1_complete (a b a' b' : Fin 2) :
    ∑ k, pauli1 k a b * star (pauli1 k a' b') = if a = a' ∧ b = b' then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Fin.sum_univ_four, pauli1] <;> norm_num

lemma S15_pauli1_sq (k : Fin 4) (a c : Fin 2) :
    ∑ b, pauli1 k a b * pauli1 k b c = if a = c then 1 else 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_two, pauli1]

lemma S15_pauli1_herm (k : Fin 4) (a b : Fin 2) : star (pauli1 k b a) = pauli1 k a b := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [pauli1]

lemma S15_pauli_herm (P : PauliString T) : (pauliMat P).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliMat, star_prod, S15_pauli1_herm]

lemma S15_pauli_sq (P : PauliString T) : pauliMat P * pauliMat P = 1 := by
  ext x z
  simp only [Matrix.mul_apply, pauliMat, ← Finset.prod_mul_distrib]
  have := Finset.prod_univ_sum (fun _ : T => (Finset.univ : Finset (Fin 2)))
    (fun v b => pauli1 (P v) (x v) b * pauli1 (P v) b (z v))
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp only [S15_pauli1_sq, Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

lemma S15_pauli_norm (P : PauliString T) : opNorm (pauliMat P) ≤ 1 := by
  unfold opNorm
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  open scoped Matrix.Norms.L2Operator in
  have h : star (pauliMat P) * pauliMat P = 1 := by
    rw [Matrix.star_eq_conjTranspose, (S15_pauli_herm P).eq, S15_pauli_sq]
  open scoped Matrix.Norms.L2Operator in
  have h2 := CStarRing.norm_star_mul_self (x := pauliMat P)
  open scoped Matrix.Norms.L2Operator in
  rw [h, CStarRing.norm_one] at h2
  open scoped Matrix.Norms.L2Operator in
  nlinarith [norm_nonneg (pauliMat P)]

lemma S15_pauli_complete (x y x' y' : Config T) :
    ∑ P : PauliString T, pauliMat P x y * star (pauliMat P x' y') =
      if x = x' ∧ y = y' then (2 : ℂ) ^ Fintype.card T else 0 := by
  simp only [pauliMat, star_prod, ← Finset.prod_mul_distrib]
  have := Finset.prod_univ_sum (fun _ : T => (Finset.univ : Finset (Fin 4)))
    (fun v k => pauli1 k (x v) (y v) * star (pauli1 k (x' v) (y' v)))
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp only [S15_pauli1_complete]
  by_cases h : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    have : ∃ v, ¬ (x v = x' v ∧ y v = y' v) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun v => (hc v).1, funext fun v => (hc v).2⟩
    obtain ⟨v, hv⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

lemma S15_pauli_parseval (X : Matrix (Config T) (Config T) ℂ) (hX : X.IsHermitian) :
    ∑ P : PauliString T, (((pauliMat P * X).trace).re) ^ 2 =
      (2 : ℝ) ^ Fintype.card T * ((Xᴴ * X).trace).re := by
  have hreal : ∀ P : PauliString T, (((pauliMat P * X).trace).re : ℂ) = (pauliMat P * X).trace := by
    intro P
    have : star ((pauliMat P * X).trace) = (pauliMat P * X).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, (S15_pauli_herm P).eq,
        Matrix.trace_mul_comm]
    exact (Complex.conj_eq_iff_re.mp this)
  have hC : ((∑ P : PauliString T, (((pauliMat P * X).trace).re) ^ 2 : ℝ) : ℂ) =
      (((2 : ℝ) ^ Fintype.card T * ((Xᴴ * X).trace).re : ℝ) : ℂ) := by
    have e1 : ∀ P : PauliString T, (pauliMat P * X).trace =
        ∑ p : Config T × Config T, pauliMat P p.1 p.2 * X p.2 p.1 := by
      intro P
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Fintype.sum_prod_type]
    have e2 : ∀ P : PauliString T, (((pauliMat P * X).trace).re : ℂ) ^ 2 =
        ∑ p : Config T × Config T, ∑ q : Config T × Config T,
          (X p.2 p.1 * star (X q.2 q.1)) * (pauliMat P p.1 p.2 * star (pauliMat P q.1 q.2)) := by
      intro P
      rw [hreal P, sq]
      nth_rewrite 2 [← hreal P]
      rw [← Complex.conj_ofReal, hreal P, e1 P]
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [map_mul]
      simp only [← starRingEnd_apply]
      ring
    push_cast
    simp only [e2]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (PauliString T)))]
    simp only [← Finset.mul_sum, S15_pauli_complete]
    have e3 : ((Xᴴ * X).trace) = ∑ p : Config T × Config T, X p.2 p.1 * star (X p.2 p.1) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    have e4 : (((Xᴴ * X).trace).re : ℂ) = (Xᴴ * X).trace := by
      have hp := (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
      rw [Complex.nonneg_iff] at hp
      exact Complex.ext rfl (by simpa using hp.2)
    rw [e4, e3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · simp; ring
    · intro q _ hq
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact hq (Prod.ext h1.symm h2.symm)
    · simp
  exact_mod_cast hC
end Pauli

section E
open MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma S15_qubit_cont (b : Fin 2) : Continuous (fun q : QubitSphere => qubitVec q b) := by
  have hc : ∀ i : Fin 4, Continuous (fun q : QubitSphere => ((q : R4) i : ℂ)) := by
    intro i
    exact Complex.continuous_ofReal.comp
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
  have h : ∀ i j : Fin 4, Continuous (fun q : QubitSphere => (⟨(q : R4) i, (q : R4) j⟩ : ℂ)) := by
    intro i j
    have : (fun q : QubitSphere => (⟨(q : R4) i, (q : R4) j⟩ : ℂ)) =
        fun q : QubitSphere => ((q : R4) i : ℂ) + ((q : R4) j : ℂ) * Complex.I := by
      funext q; apply Complex.ext <;> simp
    rw [this]
    exact (hc i).add ((hc j).mul continuous_const)
  fin_cases b
  · simpa [qubitVec] using h 0 1
  · simpa [qubitVec] using h 2 3

lemma S15_prodVec_cont (x : Config S) : Continuous (fun w : S → QubitSphere => prodVec w x) := by
  unfold prodVec
  exact continuous_finsetProd _ fun v _ => (S15_qubit_cont (x v)).comp (continuous_apply v)

lemma S15_qubit_unit (q : QubitSphere) : ∑ b, ‖qubitVec q b‖ ^ 2 = 1 := by
  have h := q.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at h
  have h2 : ∑ i, ‖(q : R4) i‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) h
    simp only [one_pow] at this
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)] at this
  rw [Fin.sum_univ_four] at h2
  simp only [Fin.sum_univ_two, qubitVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.sq_norm, Complex.normSq_mk]
  simp only [Real.norm_eq_abs, sq_abs] at h2
  nlinarith

lemma S15_prodVec_unit (w : S → QubitSphere) : IsUnitVec (prodVec w) := by
  unfold IsUnitVec prodVec
  simp only [norm_prod, ← Finset.prod_pow]
  have := Finset.prod_univ_sum (fun _ : S => (Finset.univ : Finset (Fin 2)))
    (fun v b => ‖qubitVec (w v) b‖ ^ 2)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact Finset.prod_eq_one fun v _ => S15_qubit_unit (w v)

lemma S15_expect_ketbra {ι : Type*} [Fintype ι] (v ψ : ι → ℂ) :
    expect v (ketbra ψ) = ((‖braket v ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← S13_trace_ketbra]
  push_cast
  rw [← Complex.mul_conj']
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketbra, braket, map_sum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [map_mul, ← starRingEnd_apply, Complex.conj_conj]
  ring

lemma S15_integrable (ν : Measure (S → QubitSphere)) [IsProbabilityMeasure ν]
    {F : Type*} [NormedAddCommGroup F] (f : (S → QubitSphere) → F) (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma S15_integral_p (ν : Measure (S → QubitSphere)) [IsProbabilityMeasure ν]
    (g : Op S) (hmom : ∀ x y, ∫ w, ketbra (prodVec w) x y ∂ν = g x y) (v : Vec S) :
    ∫ w, ‖braket v (prodVec w)‖ ^ 2 ∂ν = (expect v g).re := by
  have hK : ∀ x y, Continuous (fun w : S → QubitSphere => ketbra (prodVec w) x y) := by
    intro x y
    unfold ketbra
    exact (S15_prodVec_cont x).mul (continuous_star.comp (S15_prodVec_cont y))
  have hC : ∫ w, ((‖braket v (prodVec w)‖ ^ 2 : ℝ) : ℂ) ∂ν = expect v g := by
    simp only [← S15_expect_ketbra]
    simp only [expect, braket, Matrix.mulVec, dotProduct]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_const_mul, integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [integral_mul_const, hmom]
      · intro y _
        exact S15_integrable ν _ ((hK x y).mul continuous_const)
    · intro x _
      refine S15_integrable ν _ (continuous_const.mul ?_)
      exact continuous_finsetSum _ fun y _ => (hK x y).mul continuous_const
  rw [integral_complex_ofReal] at hC
  have := congrArg Complex.re hC
  simpa using this

lemma S15_cs {ι : Type*} [Fintype ι] (p c : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, p i * c i) ^ 2 ≤ ∑ i, p i * c i ^ 2 := by
  set m := ∑ i, p i * c i with hm
  have h0 : 0 ≤ ∑ i, p i * (c i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have e : ∑ i, p i * (c i - m) ^ 2 =
      ∑ i, p i * c i ^ 2 - 2 * m * (∑ i, p i * c i) + m ^ 2 * ∑ i, p i := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e, hs, ← hm] at h0
  nlinarith
end E

open MeasureTheory in
theorem solution {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (β : ℝ) (A : Finset S)
    (ν : Measure (S → QubitSphere)) [IsProbabilityMeasure ν]
    (hmom : ∀ x y, ∫ w, ketbra (prodVec w) x y ∂ν = gibbs β H x y)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hETH : ∀ O : Op A, O.IsHermitian → opNorm O ≤ 1 →
      ∑ μ, (expect (u μ) (gibbs β H)).re *
        ((expect (u μ) (embedOp A O)).re - ((embedOp A O * gibbs β H).trace).re) ^ 2 ≤ η ^ 2) :
    1 - ε⁻¹ * η * (2 : ℝ) ^ (A.card + 1) ≤
      (ν {w | traceNorm (ptrace A (diagState u (prodVec w) - gibbs β H)) / 2 < ε}).toReal := by
  obtain ⟨-, hH⟩ := S13_basis H u E hu
  obtain ⟨hgpsd, hgtr⟩ := S13_gibbs H hH β
  set p : Config S → (S → QubitSphere) → ℝ := fun μ w => ‖braket (u μ) (prodVec w)‖ ^ 2 with hp
  set c : PauliString A → Config S → ℝ := fun P μ =>
    (expect (u μ) (embedOp A (pauliMat P))).re - ((embedOp A (pauliMat P) * gibbs β H).trace).re
    with hc
  set F : (S → QubitSphere) → ℝ := fun w => ∑ P : PauliString A, (∑ μ, p μ w * c P μ) ^ 2 with hF
  have hp0 : ∀ μ w, 0 ≤ p μ w := fun μ w => by positivity
  have hsum : ∀ w, ∑ μ, p μ w = 1 := by
    intro w
    simp only [hp]
    rw [S13_parseval H u E hu]; exact S15_prodVec_unit w
  have hpc : ∀ μ, Continuous (p μ) := by
    intro μ
    simp only [hp, braket]
    exact (continuous_norm.comp (continuous_finsetSum _ fun x _ =>
      continuous_const.mul (S15_prodVec_cont x))).pow 2
  have hFc : Continuous F :=
    continuous_finsetSum _ fun P _ =>
      (continuous_finsetSum _ fun μ _ => (hpc μ).mul continuous_const).pow 2
  -- pointwise bound
  have hpt : ∀ w, traceNorm (ptrace A (diagState u (prodVec w) - gibbs β H)) ^ 2 ≤ F w := by
    intro w
    have hY : (diagState u (prodVec w) - gibbs β H).IsHermitian :=
      (S13_diag_herm u _).sub hgpsd.1
    have hXh := S13_ptrace_herm A _ hY
    have h1 := S15_traceNorm_sq _ hXh
    have h2 := S15_pauli_parseval _ hXh
    have hcard : (Fintype.card (Config A) : ℝ) = (2 : ℝ) ^ Fintype.card A := by
      simp [Config]
    rw [hcard, ← h2] at h1
    refine h1.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun P _ => ?_
    congr 1
    rw [S13_trace_ptrace, Matrix.mul_sub, Matrix.trace_sub, S13_trace_diag, Complex.sub_re,
      Complex.re_sum]
    have hs := hsum w
    simp only [hc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    exact Complex.re_ofReal_mul _ _
  -- integral bound
  have hFint : Integrable F ν := S15_integrable ν F hFc
  have hG : ∀ w, F w ≤ ∑ P : PauliString A, ∑ μ, p μ w * c P μ ^ 2 := fun w =>
    Finset.sum_le_sum fun P _ => S15_cs _ _ (fun μ => hp0 μ w) (hsum w)
  have hintp : ∀ μ, ∫ w, p μ w ∂ν = (expect (u μ) (gibbs β H)).re := fun μ =>
    S15_integral_p ν _ hmom (u μ)
  have hint : ∫ w, F w ∂ν ≤ (Fintype.card (PauliString A) : ℝ) * η ^ 2 := by
    have hGint : Integrable (fun w => ∑ P : PauliString A, ∑ μ, p μ w * c P μ ^ 2) ν :=
      S15_integrable ν _ (continuous_finsetSum _ fun P _ =>
        continuous_finsetSum _ fun μ _ => (hpc μ).mul continuous_const)
    refine (integral_mono hFint hGint hG).trans ?_
    rw [integral_finsetSum (f := fun (P : PauliString A) w => ∑ μ, p μ w * c P μ ^ 2) _
      fun P _ => S15_integrable ν _
      (continuous_finsetSum _ fun μ _ => (hpc μ).mul continuous_const)]
    have : ∀ P : PauliString A, ∫ w, ∑ μ, p μ w * c P μ ^ 2 ∂ν ≤ η ^ 2 := by
      intro P
      rw [integral_finsetSum (f := fun μ w => p μ w * c P μ ^ 2) _
        fun μ _ => S15_integrable ν _ ((hpc μ).mul continuous_const)]
      simp only [integral_mul_const, hintp]
      exact hETH (pauliMat P) (S15_pauli_herm P) (S15_pauli_norm P)
    calc ∑ P : PauliString A, ∫ w, ∑ μ, p μ w * c P μ ^ 2 ∂ν
        ≤ ∑ _P : PauliString A, η ^ 2 := Finset.sum_le_sum fun P _ => this P
      _ = _ := by simp
  have hcardP : (Fintype.card (PauliString A) : ℝ) = ((2 : ℝ) ^ A.card) ^ 2 := by
    simp [PauliString]
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  -- Markov
  have hF0 : ∀ w, 0 ≤ F w := fun w => Finset.sum_nonneg fun P _ => sq_nonneg _
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := ν) (Filter.Eventually.of_forall hF0) hFint
    (4 * ε ^ 2)
  have hBmeas : MeasurableSet {w | 4 * ε ^ 2 ≤ F w} :=
    (isClosed_le continuous_const hFc).measurableSet
  have hsub : {w | 4 * ε ^ 2 ≤ F w}ᶜ ⊆
      {w | traceNorm (ptrace A (diagState u (prodVec w) - gibbs β H)) / 2 < ε} := by
    intro w hw
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hw
    simp only [Set.mem_ofPred_eq]
    by_contra hcon
    rw [not_lt] at hcon
    have := hpt w
    nlinarith
  have hmono := measureReal_mono (μ := ν) hsub
  rw [measureReal_compl hBmeas, probReal_univ] at hmono
  change _ ≤ ν.real _
  set κ := ε⁻¹ * η * (2 : ℝ) ^ (A.card + 1) with hκ
  set b := ν.real {w | 4 * ε ^ 2 ≤ F w} with hb
  have hκ0 : 0 ≤ κ := by positivity
  rcases le_or_gt 1 κ with h1 | h1
  · have : 0 ≤ ν.real {w | traceNorm (ptrace A (diagState u (prodVec w) - gibbs β H)) / 2 < ε} :=
      measureReal_nonneg
    linarith
  · have hb1 : 4 * ε ^ 2 * b ≤ ((2 : ℝ) ^ A.card) ^ 2 * η ^ 2 := by
      rw [← hcardP]; exact hmark.trans hint
    have hκe : κ * ε = 2 * ((2 : ℝ) ^ A.card * η) := by
      rw [hκ, pow_succ]; field_simp
    have hb2 : 16 * (ε ^ 2 * b) ≤ (κ * ε) ^ 2 := by
      rw [hκe]; nlinarith
    have hb3 : 16 * b ≤ κ ^ 2 := by
      have : ε ^ 2 * (16 * b) ≤ ε ^ 2 * κ ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    nlinarith
