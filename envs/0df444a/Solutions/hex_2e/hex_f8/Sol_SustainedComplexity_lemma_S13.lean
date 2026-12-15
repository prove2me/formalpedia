-- Prove2me | solution 1 for SustainedComplexity.lemma_S13
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:00:40.675481+00:00
-- url     : https://prove2.me/submissions/6f9d79ee-84ca-4c6d-87f5-a62a75f277fe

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

theorem solution {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (β : ℝ) (ψ : Vec S) (hψ : IsUnitVec ψ)
    (A : Finset S) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hETH : WeakETH ε η β H u A (fun μ => ‖braket (u μ) ψ‖ ^ 2)) :
    TemporalThermalEquiv (η + ε / 2) β H u ψ A := by
  unfold TemporalThermalEquiv
  obtain ⟨-, hH⟩ := S13_basis H u E hu
  obtain ⟨hgpsd, hgtr⟩ := S13_gibbs H hH β
  have hY : (diagState u ψ - gibbs β H).IsHermitian := (S13_diag_herm u ψ).sub hgpsd.1
  obtain ⟨O, hOh, hO1, hT⟩ := S13_traceNorm_herm _ (S13_ptrace_herm A _ hY)
  have hsum : ∑ μ, ‖braket (u μ) ψ‖ ^ 2 = 1 := by
    rw [S13_parseval H u E hu]; exact hψ
  have hETH' := hETH O hOh hO1
  set p : Config S → ℝ := fun μ => ‖braket (u μ) ψ‖ ^ 2 with hp
  set t : ℂ := (embedOp A O * gibbs β H).trace with ht
  have hEb := S13_expect_embed_le A O hO1
  have ht1 : ‖t‖ ≤ 1 := (S13_trace_psd_le _ _ hEb hgpsd).trans hgtr
  have he1 : ∀ μ, ‖expect (u μ) (embedOp A O)‖ ≤ 1 := by
    intro μ
    refine (hEb (u μ)).trans (le_of_eq ?_)
    have h := hu.1 μ μ
    simp only [braket, if_true] at h
    have : ((∑ x, ‖u μ x‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h]; push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Complex.conj_mul']; rfl
    exact_mod_cast this
  have hexp : (embedOp A O * (diagState u ψ - gibbs β H)).trace =
      ∑ μ, ((p μ : ℝ) : ℂ) * (expect (u μ) (embedOp A O) - t) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, S13_trace_diag]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum]
    simp [ht, hp]
  rw [hT, S13_trace_ptrace, hexp]
  have hp0 : ∀ μ, 0 ≤ p μ := fun μ => by positivity
  have hbound : ‖∑ μ, ((p μ : ℝ) : ℂ) * (expect (u μ) (embedOp A O) - t)‖ ≤ 2 * η + ε := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ μ ∈ (Finset.univ : Finset (Config S)),
        ‖((p μ : ℝ) : ℂ) * (expect (u μ) (embedOp A O) - t)‖ ≤
          (if ε ≤ ‖expect (u μ) (embedOp A O) - t‖ then 2 * p μ else 0) + ε * p μ := by
      intro μ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 μ)]
      have h2 : ‖expect (u μ) (embedOp A O) - t‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        linarith [he1 μ, ht1]
      split_ifs with hc
      · nlinarith [hp0 μ]
      · rw [not_le] at hc
        nlinarith [hp0 μ]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    linarith
  have := (Complex.re_le_norm _).trans hbound
  linarith
