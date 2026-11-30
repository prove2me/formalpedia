-- Prove2me | solution 1 for QuarticGauss390.EigenBound.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:06:26.082914+00:00
-- url     : https://prove2.me/submissions/ebd06f55-608d-4ec5-b44a-8814a07d383f

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments
import Definitions.hex_96.hex_03.Def_QuarticGauss390_EigenBound_MatrixNorms
import Theorems.hex_15.hex_87.Thm_QuarticGauss390_EigenBound_lemma_3_1
import Theorems.hex_df.hex_d1.Thm_QuarticGauss390_EigenBound_eq_2_4

open Matrix
open scoped ComplexOrder

namespace QG390L32
open QuarticGauss390.EigenBound

lemma c_anti {n : ℕ} (C : CAR n) {i j : Fin (2 * n)} (h : i ≠ j) :
    C.c i * C.c j = -(C.c j * C.c i) := by
  have := C.anticomm i j
  rw [if_neg h] at this
  exact eq_neg_of_add_eq_zero_left this

lemma qOp_herm {n : ℕ} (C : CAR n) (s : Pair n) : (qOp C s)ᴴ = qOp C s := by
  unfold qOp
  rw [conjTranspose_smul, conjTranspose_mul, (C.herm _).eq, (C.herm _).eq,
    c_anti C (ne_of_lt s.2).symm]
  simp [Complex.conj_I]

lemma quadHam_herm {n : ℕ} (C : CAR n) (x : Pair n → ℝ) : (quadHam C x).IsHermitian := by
  unfold quadHam
  refine isSelfAdjoint_sum _ fun p _ => ?_
  show ((x p : ℂ) • qOp C p)ᴴ = (x p : ℂ) • qOp C p
  rw [conjTranspose_smul, qOp_herm]
  simp

lemma eigvec_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (r : ι) : ∑ p, (hA.eigenvectorBasis r) p ^ 2 = 1 := by
  have h1 : ‖hA.eigenvectorBasis r‖ = 1 := hA.eigenvectorBasis.orthonormal.1 r
  rw [EuclideanSpace.norm_eq] at h1
  have h2 := congrArg (· ^ 2) h1
  simp only [one_pow] at h2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

lemma spec_entry {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (p q : ι) :
    A p q = ∑ r, hA.eigenvalues r * ((hA.eigenvectorBasis r) p * (hA.eigenvectorBasis r) q) := by
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, mul_apply, diagonal_apply, Function.comp_apply,
    star_apply, IsHermitian.eigenvectorUnitary_apply]
  simp [ite_mul, mul_comm, mul_left_comm, mul_assoc]

lemma coefHam_spec {n : ℕ} (C : CAR n) {A : Matrix (Pair n) (Pair n) ℝ} (hA : A.IsHermitian) :
    coefHam C A = ∑ r, ((hA.eigenvalues r : ℝ) : ℂ) •
      (quadHam C (fun p => (hA.eigenvectorBasis r) p) *
        quadHam C (fun p => (hA.eigenvectorBasis r) p)) := by
  unfold coefHam quadHam
  simp only [Finset.sum_mul_sum, smul_mul_smul, Finset.smul_sum, smul_smul]
  conv_lhs =>
    arg 2; ext p; arg 2; ext q
    rw [spec_entry hA p q]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [Finset.sum_comm]

lemma trace_pure {n : ℕ} (g : Vec n) (X : Op n) :
    (pureProj g * X).trace = star g ⬝ᵥ (X *ᵥ g) := by
  simp only [pureProj, trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma pure_density {n : ℕ} (g : Vec n) (hg : IsState g) : IsDensity (pureProj g) := by
  refine ⟨posSemidef_vecMulVec_self_star g, ?_⟩
  rw [pureProj, trace_vecMulVec, dotProduct_comm]
  exact hg

lemma gauss_bdd {n : ℕ} (C : CAR n) (H : Op n) :
    BddAbove {e : ℝ | ∃ g : Vec n, IsGaussian C g ∧ e = (star g ⬝ᵥ (H *ᵥ g)).re} := by
  refine ⟨∑ i, ∑ j, ‖H i j‖, ?_⟩
  rintro e ⟨g, hg, rfl⟩
  have hgi : ∀ i, ‖g i‖ ≤ 1 := by
    intro i
    have hs := hg.1
    unfold IsState at hs
    have h1 : (star g ⬝ᵥ g).re = ∑ k, ‖g k‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show star (g k) = (starRingEnd ℂ) (g k) from rfl, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hs, Complex.one_re] at h1
    have : ‖g i‖ ^ 2 ≤ 1 := by
      rw [h1]
      exact Finset.single_le_sum (f := fun k => ‖g k‖ ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (g i)]
  calc (star g ⬝ᵥ (H *ᵥ g)).re ≤ ‖star g ⬝ᵥ (H *ᵥ g)‖ := Complex.re_le_norm _
    _ = ‖∑ i, ∑ j, star (g i) * (H i j * g j)‖ := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, ‖star (g i) * (H i j * g j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖H i j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, norm_star]
        have := hgi i; have := hgi j
        have := norm_nonneg (H i j); have := norm_nonneg (g i); have := norm_nonneg (g j)
        nlinarith [mul_le_mul_of_nonneg_left (hgi j) (norm_nonneg (H i j))]

/-- Rayleigh bound: for a density matrix, `Re Tr(ρ H) ≤ λ_i` for the largest eigenvalue. -/
lemma expect_le_max {n : ℕ} {H : Op n} (hH : H.IsHermitian) (ρ : Op n) (hρ : IsDensity ρ)
    (lam : ℝ) (hlam : ∀ i, hH.eigenvalues i ≤ lam) : (expect ρ H).re ≤ lam := by
  have hs := hH.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hs
  set U : Op n := (hH.eigenvectorUnitary : Op n)
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  set B := star U * ρ * U with hB
  have hBpsd : B.PosSemidef := by
    have := hρ.1.conjTranspose_mul_mul_same U
    simpa [hB, star_eq_conjTranspose] using this
  have htr : expect ρ H = (B * diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
    unfold expect
    have h1 := congrArg (fun M => (ρ * M).trace) hs
    try simp only at h1
    rw [h1, hB]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
    try simp only [Matrix.mul_assoc]
  have htrB : B.trace = 1 := by
    rw [hB, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]
    exact hρ.2
  rw [htr]
  simp only [trace, diag, mul_diagonal, Function.comp_apply, Complex.re_sum]
  have hdiag : ∀ i, 0 ≤ (B i i).re ∧ (B i i).im = 0 := by
    intro i
    have := hBpsd.diag_nonneg (i := i)
    exact ⟨(Complex.nonneg_iff.mp this).1, (Complex.nonneg_iff.mp this).2.symm⟩
  have hsum : ∑ i, (B i i).re = 1 := by
    have := congrArg Complex.re htrB
    simpa [trace, Complex.re_sum] using this
  calc ∑ i, (B i i * (RCLike.ofReal (hH.eigenvalues i) : ℂ)).re
      = ∑ i, (B i i).re * hH.eigenvalues i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Complex.mul_re, (hdiag i).2]
    _ ≤ ∑ i, (B i i).re * lam :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlam i) (hdiag i).1
    _ = lam := by rw [← Finset.sum_mul, hsum, one_mul]

end QG390L32

open QuarticGauss390.EigenBound QG390L32 in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (ρ : Op n) (hρ : IsDensity ρ)
    (A : Matrix (Pair n) (Pair n) ℝ) (hA : A.IsHermitian) :
    (A * momentMatrix C ρ).trace ≤
      sSup {e : ℝ | ∃ g : Vec n, IsGaussian C g ∧
        e = (A * momentMatrix C (pureProj g)).trace} + 2 * nuclearNorm hA := by
  have hAs : A.IsSymm := by
    ext i j
    have := congrFun (congrFun hA i) j
    simpa [conjTranspose_apply] using this
  obtain ⟨-, h24, -⟩ := eq_2_4 hn C
  set x : Pair n → Pair n → ℝ := fun r p => (hA.eigenvectorBasis r) p with hx
  set α : Pair n → ℝ := hA.eigenvalues with hα
  set H := coefHam C A with hHdef
  have hHsum : H = ∑ r, ((α r : ℝ) : ℂ) • (quadHam C (x r) * quadHam C (x r)) :=
    coefHam_spec C hA
  have hH : H.IsHermitian := by
    rw [hHsum]
    refine isSelfAdjoint_sum _ fun r _ => ?_
    have hq := quadHam_herm C (x r)
    show (((α r : ℝ) : ℂ) • (quadHam C (x r) * quadHam C (x r)))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_mul, hq.eq]
    simp
  -- energies of densities in terms of H
  have hEρ : ∀ σ : Op n, IsDensity σ → (A * momentMatrix C σ).trace = (expect σ H).re := by
    intro σ hσ
    rw [h24 σ hσ A hAs, Complex.ofReal_re]
  -- top eigenvector
  obtain ⟨r0, -, hr0⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  set lam := hH.eigenvalues r0
  set ψ : Vec n := ⇑(hH.eigenvectorBasis r0) with hψ
  have hψs : IsState ψ := by
    have h1 := hH.eigenvectorBasis.orthonormal.1 r0
    have h2 : inner ℂ (hH.eigenvectorBasis r0) (hH.eigenvectorBasis r0) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, h1]; simp
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
    exact h2
  have hHψ : H *ᵥ ψ = (lam : ℂ) • ψ := by
    have := hH.mulVec_eigenvectorBasis r0
    rw [hψ, this]
    ext i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    try rfl
  have hρle : (A * momentMatrix C ρ).trace ≤ lam := by
    rw [hEρ ρ hρ]
    exact expect_le_max hH ρ hρ lam (fun i => hr0 i (Finset.mem_univ i))
  -- maximal overlap Gaussian with positive real overlap
  obtain ⟨⟨g, hg, hmax, hpos⟩, h31⟩ := lemma_3_1 hn C ψ hψs
  set α0 := star g ⬝ᵥ ψ with hα0
  set a : ℝ := ‖α0‖ with ha
  have ha0 : 0 < a := hpos
  set c : ℂ := α0 / (a : ℂ) with hc
  have hcn : star c * c = 1 := by
    rw [hc, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, show (starRingEnd ℂ) α0 * α0 = ((a ^ 2 : ℝ) : ℂ) from by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    field_simp
    push_cast; ring
  set g' : Vec n := c • g with hg'
  have hg'G : IsGaussian C g' := by
    refine ⟨?_, ?_⟩
    · unfold IsState
      rw [hg', star_smul, smul_dotProduct, dotProduct_smul, hg.1]
      simp only [smul_eq_mul, mul_one]
      exact hcn
    · obtain ⟨O, hO, hann⟩ := hg.2
      exact ⟨O, hO, fun j => by rw [hg', mulVec_smul, hann j, smul_zero]⟩
  have hov : star g' ⬝ᵥ ψ = (a : ℂ) := by
    rw [hg', star_smul, smul_dotProduct, ← hα0, hc, star_div₀, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul]
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    field_simp
    push_cast; ring
  have hmax' : ∀ g'' : Vec n, IsGaussian C g'' → ‖star g'' ⬝ᵥ ψ‖ ≤ ‖star g' ⬝ᵥ ψ‖ := by
    intro g'' hg''
    rw [hov, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    exact hmax g'' hg''
  have hdens' := pure_density g' hg'G.1
  -- termwise bound
  set z : Pair n → ℂ := fun r => star g' ⬝ᵥ ((quadHam C (x r) * quadHam C (x r)) *ᵥ ψ)
  set w : Pair n → ℂ := fun r => star g' ⬝ᵥ ((quadHam C (x r) * quadHam C (x r)) *ᵥ g')
  have hzw : ∀ r, ‖z r / (a : ℂ) - w r‖ ≤ 2 := by
    intro r
    have h := h31 g' hg'G hmax' a hov ha0 (x r)
    try simp only at h
    obtain ⟨-, -, -, h4, h5⟩ := h
    have hx1 : ∑ p, x r p ^ 2 = 1 := eigvec_sq hA r
    rw [hx1] at h5
    linarith
  have hlam_eq : (lam : ℂ) * a = ∑ r, (α r : ℂ) * z r := by
    have : star g' ⬝ᵥ (H *ᵥ ψ) = (lam : ℂ) * a := by
      rw [hHψ, dotProduct_smul, hov, smul_eq_mul]
    rw [← this, hHsum, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hg'E : (A * momentMatrix C (pureProj g')).trace = ∑ r, α r * (w r).re := by
    rw [hEρ _ hdens', expect, trace_pure, hHsum, sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hlam_le : lam ≤ (A * momentMatrix C (pureProj g')).trace + 2 * nuclearNorm hA := by
    have hl : lam = ∑ r, α r * (z r / (a : ℂ)).re := by
      have : (lam : ℂ) = ∑ r, (α r : ℂ) * (z r / (a : ℂ)) := by
        have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
        have := congrArg (· / (a : ℂ)) hlam_eq
        try simp only at this
        rw [mul_div_assoc, div_self hane, mul_one] at this
        rw [this, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => by ring
      have := congrArg Complex.re this
      rw [Complex.ofReal_re, Complex.re_sum] at this
      rw [this]
      refine Finset.sum_congr rfl fun r _ => Complex.re_ofReal_mul _ _
    rw [hl, hg'E, nuclearNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have h1 : (z r / (a : ℂ)).re - (w r).re ≤ ‖z r / (a : ℂ) - w r‖ := by
      rw [← Complex.sub_re]; exact Complex.re_le_norm _
    have h2 : |(z r / (a : ℂ)).re - (w r).re| ≤ 2 := by
      refine (abs_le.mpr ⟨?_, ?_⟩)
      · have : (w r).re - (z r / (a : ℂ)).re ≤ ‖z r / (a : ℂ) - w r‖ := by
          rw [← Complex.sub_re, ← norm_neg, neg_sub]; exact Complex.re_le_norm _
        linarith [hzw r]
      · linarith [hzw r]
    have h3 : α r * ((z r / (a : ℂ)).re - (w r).re) ≤ |α r| * 2 := by
      calc α r * ((z r / (a : ℂ)).re - (w r).re)
          ≤ |α r * ((z r / (a : ℂ)).re - (w r).re)| := le_abs_self _
        _ = |α r| * |(z r / (a : ℂ)).re - (w r).re| := abs_mul _ _
        _ ≤ |α r| * 2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    show α r * (z r / (a : ℂ)).re ≤ α r * (w r).re + 2 * |hA.eigenvalues r|
    rw [← hα]
    nlinarith [h3]
  have hbdd : BddAbove {e : ℝ | ∃ g : Vec n, IsGaussian C g ∧
      e = (A * momentMatrix C (pureProj g)).trace} := by
    obtain ⟨B, hB⟩ := gauss_bdd C H
    refine ⟨B, ?_⟩
    rintro e ⟨g1, hg1, rfl⟩
    apply hB
    refine ⟨g1, hg1, ?_⟩
    rw [hEρ _ (pure_density g1 hg1.1), expect, trace_pure]
  have hle : (A * momentMatrix C (pureProj g')).trace ≤ sSup {e : ℝ | ∃ g : Vec n,
      IsGaussian C g ∧ e = (A * momentMatrix C (pureProj g)).trace} :=
    le_csSup hbdd ⟨g', hg'G, rfl⟩
  linarith
