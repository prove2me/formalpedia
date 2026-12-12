-- Prove2me | Definitions.hex_6d.hex_08.Def_ECQit07
-- name    : ECQit07
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:19:35.249303+00:00
-- url     : https://prove2.me/theorems/6d084496-0e81-5f82-8412-b16fe396b61f
-- title:
--   Boundary estimates for the trace pairing
-- statement:
--   On the two boundaries of the interpolation strip, trace norm and operator norm estimates bound the analytic trace pairing. The pairing remains bounded on the closed strip.
-- source:
--   QuAIR Team, Lean-QIT, Apache 2.0. Selected proofs adapted to Lean 4.33.1. https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/RenyiDPI/HighAlpha.lean

import Definitions.hex_d8.hex_3b.Def_ECQit06

/-
Copyright (c) 2026 QuAIR.
Released under the Apache 2.0 license.
Authors: QuAIR Team
Adapted from QuAIR/Lean-QIT c1d59b133b56e3d79efb11ee46a728d290f761f5
with compatibility changes from 8a931d4bda61ba503cfc0728704cfef5dedf2cff.
Selected results grouped for Lean 4.33.1. The original theorem names are retained.
-/

/- QIT.Information.Renyi.RenyiDPI.HighAlpha -/
section
open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State


section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator

/-- On the `p = ∞` boundary, the normalized Beigi input path is a matrix
contraction after dividing by its Schatten normalizing constant.

This strengthens the norm estimate above to the exact unit-ball condition used
by the trace-norm variational handoff. -/
theorem sandwichedRenyiBeigiNormalizedInputPath_scaled_contraction_of_re_eq_neg_half
    {A : CMatrix a} (hA : A.PosDef) (α C : ℝ) (hCpos : 0 < C)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    Matrix.conjTranspose (((C : ℂ)⁻¹) •
        sandwichedRenyiBeigiNormalizedInputPath A hA α C z) *
      (((C : ℂ)⁻¹) •
        sandwichedRenyiBeigiNormalizedInputPath A hA α C z) ≤ 1 := by
  let e : ℂ := (2 * (α : ℂ)) * z + (α : ℂ)
  let scalar : ℂ := Complex.exp (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ))
  let c : ℂ := (C : ℂ)⁻¹ * scalar
  let P : CMatrix a := cMatrixPosDefComplexPower A hA e
  have he_re : e.re = 0 := by
    simp [e, hz]
    ring
  have hscalar_norm : ‖scalar‖ = C := by
    have hre :
        (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ)).re =
          Real.log C := by
      simp [Complex.mul_re, he_re]
    calc
      ‖scalar‖ = Real.exp (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ)).re := by
          simp [scalar, Complex.norm_exp]
      _ = Real.exp (Real.log C) := by rw [hre]
      _ = C := Real.exp_log hCpos
  have hc_norm : ‖c‖ = 1 := by
    calc
      ‖c‖ = ‖(C : ℂ)⁻¹‖ * ‖scalar‖ := by simp [c]
      _ = ‖(C : ℂ)‖⁻¹ * C := by rw [norm_inv, hscalar_norm]
      _ = C⁻¹ * C := by
            have hCnorm : ‖(C : ℂ)‖ = C := by
              rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hCpos)]
            rw [hCnorm]
      _ = 1 := by field_simp [ne_of_gt hCpos]
  have hc_star_mul : star c * c = 1 := by
    have hnormSq : Complex.normSq c = 1 := by
      rw [Complex.normSq_eq_norm_sq, hc_norm]
      norm_num
    change (starRingEnd ℂ) c * c = 1
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hnormSq
  have hc_mul_star : c * star c = 1 := by
    rw [mul_comm]
    exact hc_star_mul
  have hc_mul_star' : c * (starRingEnd ℂ) c = 1 := by
    simpa using hc_mul_star
  have hPunit : Matrix.conjTranspose P * P = (1 : CMatrix a) := by
    simpa [P, Matrix.star_eq_conjTranspose] using
      cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero hA he_re
  have hpath :
      ((C : ℂ)⁻¹) • sandwichedRenyiBeigiNormalizedInputPath A hA α C z =
        c • P := by
    simp [sandwichedRenyiBeigiNormalizedInputPath, scalar, c, P, e, smul_smul,
      mul_assoc]
  rw [hpath]
  have heq :
      Matrix.conjTranspose (c • P) * (c • P) = (1 : CMatrix a) := by
    simp [Matrix.conjTranspose_smul, hPunit, smul_smul, hc_mul_star']
  rw [heq]

/-- Imaginary positive-definite complex powers are contractions in matrix
unit-ball form. -/
theorem cMatrixPosDefComplexPower_contraction_of_re_eq_zero
    {A : CMatrix a} (hA : A.PosDef) {z : ℂ} (hz : z.re = 0) :
    Matrix.conjTranspose (cMatrixPosDefComplexPower A hA z) *
        cMatrixPosDefComplexPower A hA z ≤ 1 := by
  have hunit :
      Matrix.conjTranspose (cMatrixPosDefComplexPower A hA z) *
          cMatrixPosDefComplexPower A hA z = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero hA hz
  rw [hunit]

/-- Left and right multiplication by the same imaginary reference power
preserves the matrix unit ball. -/
theorem cMatrixPosDefComplexPower_mul_mul_contraction_of_re_eq_zero
    {A : CMatrix a} (hA : A.PosDef) {z : ℂ} (hz : z.re = 0)
    {X : CMatrix a} (hX : Matrix.conjTranspose X * X ≤ 1) :
    Matrix.conjTranspose
        (cMatrixPosDefComplexPower A hA z * X *
          cMatrixPosDefComplexPower A hA z) *
      (cMatrixPosDefComplexPower A hA z * X *
          cMatrixPosDefComplexPower A hA z) ≤ 1 := by
  let U : CMatrix a := cMatrixPosDefComplexPower A hA z
  have hU : Matrix.conjTranspose U * U ≤ 1 :=
    cMatrixPosDefComplexPower_contraction_of_re_eq_zero hA hz
  have hUX : Matrix.conjTranspose (U * X) * (U * X) ≤ 1 :=
    MatrixMap.cMatrix_contraction_mul U X hU hX
  simpa [Matrix.mul_assoc, U] using
    MatrixMap.cMatrix_contraction_mul (U * X) U hUX hU

/-- Beigi right-boundary factorization for the source-faithful weighted map.

On the line `Re z = -1/2`, the analytic map
`X ↦ τ^z Φ(σ^{-z} X σ^{-z}) τ^z` factors as imaginary unitary rotations of
the real `z = -1/2` unital Kraus endpoint. -/
theorem sandwichedRenyiWeightedMapComplex_eq_imaginary_conj_of_re_eq_neg_half
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (z : ℂ) (X : CMatrix a) :
    let u : ℂ := z + ((1 / 2 : ℝ) : ℂ)
    let Uτ : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ u
    let Uσ : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-u)
    sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z X =
      Uτ *
        MatrixMap.ofKraus
          (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K
            (((-(1 / 2 : ℝ)) : ℝ) : ℂ))
          (Uσ * X * Uσ) *
        Uτ := by
  let u : ℂ := z + ((1 / 2 : ℝ) : ℂ)
  let Uτ : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ u
  let Uσ : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-u)
  let T0 : CMatrix b :=
    cMatrixPosDefComplexPower τ.matrix hτ (((-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let S0 : CMatrix a :=
    cMatrixPosDefComplexPower σ.matrix hσ (((1 / 2 : ℝ) : ℝ) : ℂ)
  have hT_left :
      cMatrixPosDefComplexPower τ.matrix hτ z = Uτ * T0 := by
    have h :=
      cMatrixPosDefComplexPower_add hτ u (((-(1 / 2 : ℝ)) : ℝ) : ℂ)
    have hsum : u + (((-(1 / 2 : ℝ)) : ℝ) : ℂ) = z := by
      simp [u]
    rw [hsum] at h
    exact h.symm
  have hT_right :
      cMatrixPosDefComplexPower τ.matrix hτ z = T0 * Uτ := by
    have h :=
      cMatrixPosDefComplexPower_add hτ (((-(1 / 2 : ℝ)) : ℝ) : ℂ) u
    have hsum : (((-(1 / 2 : ℝ)) : ℝ) : ℂ) + u = z := by
      simp [u]
    rw [hsum] at h
    exact h.symm
  have hS_left :
      cMatrixPosDefComplexPower σ.matrix hσ (-z) = S0 * Uσ := by
    have h :=
      cMatrixPosDefComplexPower_add hσ (((1 / 2 : ℝ) : ℝ) : ℂ) (-u)
    have hsum : (((1 / 2 : ℝ) : ℝ) : ℂ) + -u = -z := by
      simp [u]
    rw [hsum] at h
    exact h.symm
  have hS_right :
      cMatrixPosDefComplexPower σ.matrix hσ (-z) = Uσ * S0 := by
    have h :=
      cMatrixPosDefComplexPower_add hσ (-u) (((1 / 2 : ℝ) : ℝ) : ℂ)
    have hsum : -u + (((1 / 2 : ℝ) : ℝ) : ℂ) = -z := by
      simp [u]
    rw [hsum] at h
    exact h.symm
  have hM :
      MatrixMap.ofKraus
          (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K
            (((-(1 / 2 : ℝ)) : ℝ) : ℂ))
          (Uσ * X * Uσ) =
        T0 * MatrixMap.ofKraus K (S0 * (Uσ * X * Uσ) * S0) * T0 := by
    have hreal :=
      sandwichedRenyiWeightedMapComplex_ofReal_eq_ofKraus
        σ hσ τ hτ K (-(1 / 2 : ℝ)) (Uσ * X * Uσ)
    rw [← hreal]
    unfold sandwichedRenyiWeightedMapComplex
    change
      cMatrixPosDefComplexPower τ.matrix hτ (((-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          MatrixMap.ofKraus K
            (cMatrixPosDefComplexPower σ.matrix hσ
                (-((((-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
              (Uσ * X * Uσ) *
              cMatrixPosDefComplexPower σ.matrix hσ
                (-((((-(1 / 2 : ℝ)) : ℝ) : ℂ)))) *
          cMatrixPosDefComplexPower τ.matrix hτ (((-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        T0 * MatrixMap.ofKraus K (S0 * (Uσ * X * Uσ) * S0) * T0
    have hneg : -((((-(1 / 2 : ℝ)) : ℝ) : ℂ)) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by
      norm_num
    rw [hneg]
  unfold sandwichedRenyiWeightedMapComplex
  change
    cMatrixPosDefComplexPower τ.matrix hτ z *
        MatrixMap.ofKraus K
          (cMatrixPosDefComplexPower σ.matrix hσ (-z) * X *
            cMatrixPosDefComplexPower σ.matrix hσ (-z)) *
        cMatrixPosDefComplexPower τ.matrix hτ z =
      Uτ *
        MatrixMap.ofKraus
          (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K
            (((-(1 / 2 : ℝ)) : ℝ) : ℂ))
          (Uσ * X * Uσ) *
        Uτ
  nth_rewrite 1 [hT_left]
  nth_rewrite 1 [hT_right]
  nth_rewrite 1 [hS_left]
  nth_rewrite 1 [hS_right]
  rw [hM]
  have hinside :
      (S0 * Uσ) * X * (Uσ * S0) =
        S0 * (Uσ * X * Uσ) * S0 := by
    noncomm_ring
  rw [hinside]
  noncomm_ring

end BeigiInputOperatorEndpoint

/-- The normalized Beigi input path and dual path satisfy the analytic
`DiffContOnCl` condition required by the local three-lines handoff. -/
theorem sandwichedRenyiWeightedTraceFamily_diffContOnCl_normalizedBeigiPaths
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (A : CMatrix a) (hA : A.PosDef)
    (B : CMatrix b) (hB : B.PosDef)
    (α q C : ℝ) :
    DiffContOnCl ℂ
      (fun w : ℂ =>
        sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C)
          (sandwichedRenyiBeigiDualPath B hB q) (-(w / 2)))
      (Complex.HadamardThreeLines.verticalStrip 0 1) :=
  sandwichedRenyiWeightedTraceFamily_diffContOnCl_of_differentiable_paths
    σ hσ τ hτ K
    (sandwichedRenyiBeigiNormalizedInputPath A hA α C)
    (sandwichedRenyiBeigiDualPath B hB q)
    (sandwichedRenyiBeigiNormalizedInputPath_differentiable A hA α C)
    (sandwichedRenyiBeigiDualPath_differentiable B hB q)

section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator

private theorem bddAbove_norm_mul_of_bddAbove
    {ι R : Type*} [SeminormedRing R] {s : Set ι} {f g : ι → R}
    (hf : BddAbove ((norm ∘ f) '' s))
    (hg : BddAbove ((norm ∘ g) '' s)) :
    BddAbove ((norm ∘ fun x => f x * g x) '' s) := by
  rcases hf with ⟨Cf, hCf⟩
  rcases hg with ⟨Cg, hCg⟩
  refine ⟨max (Cf * Cg) 0, ?_⟩
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  have hf_le : ‖f x‖ ≤ Cf := hCf ⟨x, hx, rfl⟩
  have hg_le : ‖g x‖ ≤ Cg := hCg ⟨x, hx, rfl⟩
  have hf_nonneg : 0 ≤ Cf := (norm_nonneg (f x)).trans hf_le
  have hprod : ‖f x‖ * ‖g x‖ ≤ Cf * Cg :=
    mul_le_mul hf_le hg_le (norm_nonneg (g x)) hf_nonneg
  calc
    ‖f x * g x‖ ≤ ‖f x‖ * ‖g x‖ := norm_mul_le _ _
    _ ≤ Cf * Cg := hprod
    _ ≤ max (Cf * Cg) 0 := le_max_left _ _

private theorem bddAbove_norm_smul_of_bddAbove
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set ι} {c : ι → ℂ} {f : ι → E}
    (hc : BddAbove ((norm ∘ c) '' s))
    (hf : BddAbove ((norm ∘ f) '' s)) :
    BddAbove ((norm ∘ fun x => c x • f x) '' s) := by
  rcases hc with ⟨Cc, hCc⟩
  rcases hf with ⟨Cf, hCf⟩
  refine ⟨max (Cc * Cf) 0, ?_⟩
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  have hc_le : ‖c x‖ ≤ Cc := hCc ⟨x, hx, rfl⟩
  have hf_le : ‖f x‖ ≤ Cf := hCf ⟨x, hx, rfl⟩
  have hc_nonneg : 0 ≤ Cc := (norm_nonneg (c x)).trans hc_le
  have hprod : ‖c x‖ * ‖f x‖ ≤ Cc * Cf :=
    mul_le_mul hc_le hf_le (norm_nonneg (f x)) hc_nonneg
  calc
    ‖c x • f x‖ = ‖c x‖ * ‖f x‖ := norm_smul _ _
    _ ≤ Cc * Cf := hprod
    _ ≤ max (Cc * Cf) 0 := le_max_left _ _

private theorem bddAbove_norm_linearMap_of_bddAbove
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Set ι} {f : ι → E} (L : E →ₗ[ℂ] F)
    (hf : BddAbove ((norm ∘ f) '' s)) :
    BddAbove ((norm ∘ fun x => L (f x)) '' s) := by
  rcases hf with ⟨C, hC⟩
  let C' : ℝ := max C 0
  let Lc : E →L[ℂ] F := LinearMap.toContinuousLinearMap L
  refine ⟨‖Lc‖ * C', ?_⟩
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  have hf_le_C : ‖f x‖ ≤ C := hC ⟨x, hx, rfl⟩
  have hf_le : ‖f x‖ ≤ C' := hf_le_C.trans (le_max_left C 0)
  have hL : ‖L (f x)‖ ≤ ‖Lc‖ * ‖f x‖ := by
    simpa [Lc, LinearMap.coe_toContinuousLinearMap] using Lc.le_opNorm (f x)
  exact hL.trans (mul_le_mul_of_nonneg_left hf_le (norm_nonneg Lc))

/-- Positive-definite complex powers have operator norm depending only on the
real part of the exponent. This is the boundedness ingredient that prevents
the Beigi strip from growing in the imaginary direction. -/
theorem cMatrixPosDefComplexPower_l2OperatorNorm_eq_re
    {A : CMatrix a} (hA : A.PosDef) (z : ℂ) :
    ‖cMatrixPosDefComplexPower A hA z‖ =
      ‖cMatrixPosDefComplexPower A hA ((z.re : ℝ) : ℂ)‖ := by
  let Pz : CMatrix a := cMatrixPosDefComplexPower A hA z
  let Pr : CMatrix a := cMatrixPosDefComplexPower A hA ((z.re : ℝ) : ℂ)
  have hzstar : Matrix.conjTranspose Pz * Pz = CFC.rpow A (2 * z.re) := by
    simpa [Pz, Matrix.star_eq_conjTranspose] using
      cMatrixPosDefComplexPower_star_mul_self hA z
  have hr_re : (((z.re : ℝ) : ℂ)).re = z.re := by simp
  have hrstar : Matrix.conjTranspose Pr * Pr = CFC.rpow A (2 * z.re) := by
    simpa [Pr, hr_re, Matrix.star_eq_conjTranspose] using
      cMatrixPosDefComplexPower_star_mul_self hA (((z.re : ℝ) : ℂ))
  have hzsq : ‖Pz‖ * ‖Pz‖ = ‖CFC.rpow A (2 * z.re)‖ := by
    calc
      ‖Pz‖ * ‖Pz‖ = ‖Matrix.conjTranspose Pz * Pz‖ := by
        simpa [Matrix.star_eq_conjTranspose] using
          (CStarRing.norm_star_mul_self (x := Pz)).symm
      _ = ‖CFC.rpow A (2 * z.re)‖ := by rw [hzstar]
  have hrsq : ‖Pr‖ * ‖Pr‖ = ‖CFC.rpow A (2 * z.re)‖ := by
    calc
      ‖Pr‖ * ‖Pr‖ = ‖Matrix.conjTranspose Pr * Pr‖ := by
        simpa [Matrix.star_eq_conjTranspose] using
          (CStarRing.norm_star_mul_self (x := Pr)).symm
      _ = ‖CFC.rpow A (2 * z.re)‖ := by rw [hrstar]
  have hsq : ‖Pz‖ ^ 2 = ‖Pr‖ ^ 2 := by
    rw [pow_two, pow_two, hzsq, hrsq]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim id (fun hneg => by
    have hpz := norm_nonneg Pz
    have hpr := norm_nonneg Pr
    nlinarith)

private theorem cMatrixPosDefComplexPower_l2OperatorNorm_bddAbove_of_affine_re_mem_Icc
    {A : CMatrix a} (hA : A.PosDef) (m c l u : ℝ) :
    BddAbove ((norm ∘
      (fun z : ℂ => cMatrixPosDefComplexPower A hA (((m : ℂ) * z + (c : ℂ))))) ''
      (Complex.re ⁻¹' Set.Icc l u)) := by
  let g : ℝ → ℝ := fun t =>
    ‖cMatrixPosDefComplexPower A hA (((m * t + c : ℝ) : ℂ))‖
  have hgcont : Continuous g := by
    have hcpow : Continuous fun t : ℝ =>
        cMatrixPosDefComplexPower A hA (((m * t + c : ℝ) : ℂ)) := by
      have hd := cMatrixPosDefComplexPower_differentiable hA
      exact hd.continuous.comp (by fun_prop)
    simpa [g] using hcpow.norm
  have hbddg : BddAbove (g '' Set.Icc l u) :=
    isCompact_Icc.bddAbove_image hgcont.continuousOn
  rcases hbddg with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro y hy
  rcases hy with ⟨z, hz, rfl⟩
  have harg_re : (((m : ℂ) * z + (c : ℂ))).re = m * z.re + c := by
    simp [Complex.mul_re]
  have hnorm :=
    cMatrixPosDefComplexPower_l2OperatorNorm_eq_re hA (((m : ℂ) * z + (c : ℂ)))
  calc
    ‖cMatrixPosDefComplexPower A hA (((m : ℂ) * z + (c : ℂ)))‖ =
        g z.re := by
          rw [hnorm]
          simp [g, harg_re]
    _ ≤ C := hC ⟨z.re, hz, rfl⟩

private theorem complex_exp_affine_norm_bddAbove_of_re_mem_Icc
    (m c C l u : ℝ) :
    BddAbove ((norm ∘
      (fun z : ℂ =>
        Complex.exp (((1 : ℂ) - ((m : ℂ) * z + (c : ℂ))) *
          ((Real.log C : ℝ) : ℂ)))) ''
      (Complex.re ⁻¹' Set.Icc l u)) := by
  let g : ℝ → ℝ := fun t =>
    ‖Complex.exp (((1 : ℂ) - (((m * t + c : ℝ) : ℂ))) *
      ((Real.log C : ℝ) : ℂ))‖
  have hgcont : Continuous g := by
    simpa [g] using
      ((Complex.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ =>
        ((1 : ℂ) - (((m * t + c : ℝ) : ℂ))) *
          ((Real.log C : ℝ) : ℂ))).norm)
  have hbddg : BddAbove (g '' Set.Icc l u) :=
    isCompact_Icc.bddAbove_image hgcont.continuousOn
  rcases hbddg with ⟨D, hD⟩
  refine ⟨D, ?_⟩
  intro y hy
  rcases hy with ⟨z, hz, rfl⟩
  have harg_re : (((m : ℂ) * z + (c : ℂ))).re = m * z.re + c := by
    simp [Complex.mul_re]
  have hnorm :
      ‖Complex.exp (((1 : ℂ) - ((m : ℂ) * z + (c : ℂ))) *
          ((Real.log C : ℝ) : ℂ))‖ =
        g z.re := by
    simp [g, harg_re, Complex.norm_exp, Complex.mul_re]
  calc
    ‖Complex.exp (((1 : ℂ) - ((m : ℂ) * z + (c : ℂ))) *
        ((Real.log C : ℝ) : ℂ))‖ = g z.re := hnorm
    _ ≤ D := hD ⟨z.re, hz, rfl⟩

/-- The normalized Beigi input path is bounded on the closed interpolation
strip. -/
theorem sandwichedRenyiBeigiNormalizedInputPath_bddAbove_closedStrip
    {A : CMatrix a} (hA : A.PosDef) (α C : ℝ) :
    BddAbove ((norm ∘ fun w : ℂ =>
      sandwichedRenyiBeigiNormalizedInputPath A hA α C (-(w / 2))) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  change BddAbove ((norm ∘ fun w : ℂ =>
      sandwichedRenyiBeigiNormalizedInputPath A hA α C (-(w / 2))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1))
  have hscalar : BddAbove ((norm ∘ fun w : ℂ =>
      Complex.exp (((1 : ℂ) - (((-α : ℝ) : ℂ) * w + (α : ℂ))) *
        ((Real.log C : ℝ) : ℂ))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1)) :=
    complex_exp_affine_norm_bddAbove_of_re_mem_Icc (-α) α C 0 1
  have hpow : BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (((-α : ℝ) : ℂ) * w + (α : ℂ))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1)) :=
    cMatrixPosDefComplexPower_l2OperatorNorm_bddAbove_of_affine_re_mem_Icc
      hA (-α) α 0 1
  have h := bddAbove_norm_smul_of_bddAbove
    (s := Complex.re ⁻¹' Set.Icc (0 : ℝ) 1) hscalar hpow
  convert! h using 6
  ext w
  simp [sandwichedRenyiBeigiNormalizedInputPath]
  ring_nf

/-- The Beigi dual path is bounded on the closed interpolation strip. -/
theorem sandwichedRenyiBeigiDualPath_bddAbove_closedStrip
    {B : CMatrix b} (hB : B.PosDef) (q : ℝ) :
    BddAbove ((norm ∘ fun w : ℂ =>
      sandwichedRenyiBeigiDualPath B hB q (-(w / 2))) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  change BddAbove ((norm ∘ fun w : ℂ =>
      sandwichedRenyiBeigiDualPath B hB q (-(w / 2))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1))
  have hraw : BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower B hB (((q : ℂ) * w + (0 : ℂ)))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1)) :=
    cMatrixPosDefComplexPower_l2OperatorNorm_bddAbove_of_affine_re_mem_Icc
      hB q 0 0 1
  rcases hraw with ⟨D, hD⟩
  refine ⟨D, ?_⟩
  intro y hy
  rcases hy with ⟨w, hw, rfl⟩
  have harg : -(2 * (q : ℂ) * (-(w / 2))) = (q : ℂ) * w + 0 := by
    ring_nf
  have hle := hD ⟨w, hw, rfl⟩
  unfold sandwichedRenyiBeigiDualPath
  change ‖cMatrixPosDefComplexPower B hB (-(2 * (q : ℂ) * (-(w / 2))))‖ ≤ D
  rw [harg]
  simpa [Function.comp_def] using hle

private theorem cMatrixPosDefComplexPower_bddAbove_neg_half_closedStrip
    {A : CMatrix a} (hA : A.PosDef) :
    BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (-(w / 2))) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  change BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (-(w / 2))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1))
  let m : ℝ := -(1 / 2)
  have hraw :
      BddAbove ((norm ∘ fun w : ℂ =>
        cMatrixPosDefComplexPower A hA (((m : ℂ) * w + (0 : ℂ)))) ''
        (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1)) :=
    cMatrixPosDefComplexPower_l2OperatorNorm_bddAbove_of_affine_re_mem_Icc
      (A := A) hA (m := m) (c := 0) (l := 0) (u := 1)
  rcases hraw with ⟨D, hD⟩
  refine ⟨D, ?_⟩
  intro y hy
  rcases hy with ⟨w, hw, rfl⟩
  have harg : -(w / 2) = ((m : ℂ) * w + (0 : ℂ)) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    calc
      -(w / 2) = -((1 / 2 : ℂ) * w) := by ring
      _ = ((m : ℂ) * w + (0 : ℂ)) := by
            simp [m, hhalf, neg_mul]
  have hle := hD ⟨w, hw, rfl⟩
  simpa [Function.comp_def, harg] using hle

private theorem cMatrixPosDefComplexPower_bddAbove_pos_half_closedStrip
    {A : CMatrix a} (hA : A.PosDef) :
    BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (w / 2)) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  change BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (w / 2)) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1))
  let m : ℝ := 1 / 2
  have hraw : BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (((m : ℂ) * w + (0 : ℂ)))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1)) :=
    cMatrixPosDefComplexPower_l2OperatorNorm_bddAbove_of_affine_re_mem_Icc
      (A := A) hA (m := m) (c := 0) (l := 0) (u := 1)
  rcases hraw with ⟨D, hD⟩
  refine ⟨D, ?_⟩
  intro y hy
  rcases hy with ⟨w, hw, rfl⟩
  have harg : w / 2 = ((m : ℂ) * w + (0 : ℂ)) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    calc
      w / 2 = (1 / 2 : ℂ) * w := by ring
      _ = ((m : ℂ) * w + (0 : ℂ)) := by
            simp [m, hhalf]
  have hle := hD ⟨w, hw, rfl⟩
  simpa [Function.comp_def, harg] using hle

/-- The normalized Beigi scalar trace family is bounded on the closed strip.

This discharges the remaining analytic side condition required by
Hadamard three-lines. The proof is purely a finite-dimensional boundedness
argument: each complex-power factor has norm depending only on the real part,
and the remaining operations are continuous linear maps and matrix products. -/
theorem sandwichedRenyiWeightedTraceFamily_normalizedBeigi_bddAbove_closedStrip
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (A : CMatrix a) (hA : A.PosDef)
    (B : CMatrix b) (hB : B.PosDef)
    (α q C : ℝ) :
    BddAbove
      ((norm ∘
        (fun w : ℂ =>
          sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
            (sandwichedRenyiBeigiNormalizedInputPath A hA α C)
            (sandwichedRenyiBeigiDualPath B hB q) (-(w / 2)))) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  let s : Set ℂ := Complex.HadamardThreeLines.verticalClosedStrip 0 1
  let Tpath : ℂ → CMatrix b := fun w =>
    cMatrixPosDefComplexPower τ.matrix hτ (-(w / 2))
  let Spath : ℂ → CMatrix a := fun w =>
    cMatrixPosDefComplexPower σ.matrix hσ (w / 2)
  let Apath : ℂ → CMatrix a := fun w =>
    sandwichedRenyiBeigiNormalizedInputPath A hA α C (-(w / 2))
  let Bpath : ℂ → CMatrix b := fun w =>
    sandwichedRenyiBeigiDualPath B hB q (-(w / 2))
  have hT : BddAbove ((norm ∘ Tpath) '' s) := by
    simpa [s, Tpath] using
      cMatrixPosDefComplexPower_bddAbove_neg_half_closedStrip hτ
  have hS : BddAbove ((norm ∘ Spath) '' s) := by
    simpa [s, Spath] using
      cMatrixPosDefComplexPower_bddAbove_pos_half_closedStrip hσ
  have hApath : BddAbove ((norm ∘ Apath) '' s) := by
    simpa [s, Apath] using
      sandwichedRenyiBeigiNormalizedInputPath_bddAbove_closedStrip hA α C
  have hBpath : BddAbove ((norm ∘ Bpath) '' s) := by
    simpa [s, Bpath] using
      sandwichedRenyiBeigiDualPath_bddAbove_closedStrip hB q
  have hSA : BddAbove ((norm ∘ fun w : ℂ => Spath w * Apath w) '' s) :=
    bddAbove_norm_mul_of_bddAbove hS hApath
  have hSAS : BddAbove ((norm ∘ fun w : ℂ => Spath w * Apath w * Spath w) '' s) :=
    bddAbove_norm_mul_of_bddAbove hSA hS
  have hK : BddAbove
      ((norm ∘ fun w : ℂ => MatrixMap.ofKraus K (Spath w * Apath w * Spath w)) ''
        s) :=
    bddAbove_norm_linearMap_of_bddAbove (MatrixMap.ofKraus K) hSAS
  have hTK : BddAbove
      ((norm ∘ fun w : ℂ => Tpath w *
        MatrixMap.ofKraus K (Spath w * Apath w * Spath w)) '' s) :=
    bddAbove_norm_mul_of_bddAbove hT hK
  have hTKT : BddAbove
      ((norm ∘ fun w : ℂ => Tpath w *
        MatrixMap.ofKraus K (Spath w * Apath w * Spath w) * Tpath w) '' s) :=
    bddAbove_norm_mul_of_bddAbove hTK hT
  have hPair : BddAbove
      ((norm ∘ fun w : ℂ =>
        (Tpath w * MatrixMap.ofKraus K (Spath w * Apath w * Spath w) *
          Tpath w) * Bpath w) '' s) :=
    bddAbove_norm_mul_of_bddAbove hTKT hBpath
  have hTrace : BddAbove
      ((norm ∘ fun w : ℂ =>
        (Matrix.traceLinearMap b ℂ ℂ)
          ((Tpath w * MatrixMap.ofKraus K (Spath w * Apath w * Spath w) *
            Tpath w) * Bpath w)) '' s) :=
    bddAbove_norm_linearMap_of_bddAbove (Matrix.traceLinearMap b ℂ ℂ) hPair
  simpa [s, Tpath, Spath, Apath, Bpath,
    sandwichedRenyiWeightedTraceFamily, sandwichedRenyiWeightedMapComplex,
    Matrix.mul_assoc] using hTrace

end BeigiClosedStripBoundedness

/-- Concrete left-boundary estimate for the normalized Beigi paths, reducing
the remaining endpoint work to the normalized input-path trace-norm bound.

All channel and reference-factor algebra is discharged here: the Kraus map is
used only through trace preservation, and the boundary complex powers are used
only through their contraction identities. -/
theorem sandwichedRenyiWeightedTraceFamily_normalizedBeigi_left_bound
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (A : CMatrix a) (hA : A.PosDef)
    (B : CMatrix b) (hB : B.PosDef)
    (α q C : ℝ)
    (hAtrace : ∀ z : ℂ, z.re = 0 →
      traceNorm (sandwichedRenyiBeigiNormalizedInputPath A hA α C z) ≤ C) :
    ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C)
          (sandwichedRenyiBeigiDualPath B hB q) z‖ ≤ C := by
  intro z hzmem
  have hz : z.re = 0 := by simpa using hzmem
  have hS : Matrix.conjTranspose (cMatrixPosDefComplexPower σ.matrix hσ (-z)) *
      cMatrixPosDefComplexPower σ.matrix hσ (-z) = 1 := by
    have hneg : (-z).re = 0 := by simp [hz]
    simpa [Matrix.star_eq_conjTranspose] using
      cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero hσ hneg
  have hT : Matrix.conjTranspose (cMatrixPosDefComplexPower τ.matrix hτ z) *
      cMatrixPosDefComplexPower τ.matrix hτ z = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero hτ hz
  have hBcontraction :
      Matrix.conjTranspose (sandwichedRenyiBeigiDualPath B hB q z) *
          sandwichedRenyiBeigiDualPath B hB q z ≤ 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (show star (sandwichedRenyiBeigiDualPath B hB q z) *
          sandwichedRenyiBeigiDualPath B hB q z ≤ 1 from by
        rw [sandwichedRenyiBeigiDualPath_star_mul_self_of_re_eq_zero hB q hz])
  exact sandwichedRenyiWeightedTraceFamily_left_bound_of_traceNorm
    σ hσ τ hτ K hTP
    (sandwichedRenyiBeigiNormalizedInputPath A hA α C)
    (sandwichedRenyiBeigiDualPath B hB q) C z
    hS hT hBcontraction (hAtrace z hz)

/-- Fully discharged left-boundary estimate for the normalized Beigi paths.

This is the `p = 1` endpoint in the α > 1 Beigi interpolation spine, up to the
standard positivity of the normalizing Schatten value. -/
theorem sandwichedRenyiWeightedTraceFamily_normalizedBeigi_left_bound_of_pos
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (A : CMatrix a) (hA : A.PosDef)
    (B : CMatrix b) (hB : B.PosDef)
    {α q : ℝ} (hα : 0 < α)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩) :
    ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α
            (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩))
          (sandwichedRenyiBeigiDualPath B hB q) z‖ ≤
        psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩ := by
  exact sandwichedRenyiWeightedTraceFamily_normalizedBeigi_left_bound
    σ hσ τ hτ K hTP A hA B hB α q
    (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩)
    (fun z hz =>
      sandwichedRenyiBeigiNormalizedInputPath_traceNorm_le_of_re_eq_zero
        hA hα rfl hCpos hz)

/-- Right-boundary trace-family estimate from the weighted output
operator-contraction condition.

This isolates the remaining `p = ∞` Beigi endpoint: once the weighted output
matrix is in the operator unit ball after scaling by `C`, the dual path's
trace-norm unit-ball condition gives the scalar trace-family bound. -/
theorem sandwichedRenyiWeightedTraceFamily_right_bound_of_scaled_contraction
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    {C : ℝ} (hCpos : 0 < C) :
    (∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      Matrix.conjTranspose (((C : ℂ)⁻¹) •
          sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z (Apath z)) *
        (((C : ℂ)⁻¹) •
          sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z (Apath z)) ≤ 1) →
    (∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      traceNorm (Bpath z) ≤ 1) →
    ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z‖ ≤ C := by
  intro hW hB z hz
  let W : CMatrix b := sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z (Apath z)
  let Y : CMatrix b := Bpath z
  have hpair :=
    MatrixMap.abs_trace_mul_le_of_traceNorm_le_one_of_scaled_contraction
      Y W hCpos (by simpa [Y] using hB z hz) (by simpa [W] using hW z hz)
  simpa [sandwichedRenyiWeightedTraceFamily, W, Y, Complex.abs] using hpair

/-- Concrete normalized Beigi right-boundary handoff.

The theorem discharges the dual-path trace-norm endpoint from the `q`-unit-ball
hypothesis and leaves only the source-critical weighted-map operator
contraction as an assumption. -/
theorem sandwichedRenyiWeightedTraceFamily_normalizedBeigi_right_bound_of_scaled_contraction
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (A : CMatrix a) (hA : A.PosDef)
    (B : CMatrix b) (hB : B.PosDef)
    {α q : ℝ} (hα : 0 < α)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1)
    (hW : ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      Matrix.conjTranspose (((psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩ : ℂ)⁻¹) •
          sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
            (sandwichedRenyiBeigiNormalizedInputPath A hA α
              (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩) z)) *
        (((psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩ : ℂ)⁻¹) •
          sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
            (sandwichedRenyiBeigiNormalizedInputPath A hA α
              (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩) z)) ≤ 1) :
    ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α
            (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩))
          (sandwichedRenyiBeigiDualPath B hB q) z‖ ≤
        psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩ := by
  exact sandwichedRenyiWeightedTraceFamily_right_bound_of_scaled_contraction
    σ hσ τ hτ K
    (sandwichedRenyiBeigiNormalizedInputPath A hA α
      (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩))
    (sandwichedRenyiBeigiDualPath B hB q)
    hCpos hW
    (fun z hz =>
      sandwichedRenyiBeigiDualPath_traceNorm_le_one_of_re_eq_neg_half
        hB hBq (by simpa using hz))

/-- Schrödinger-side reference orbit for the complex rotated Kraus family.

If the original Kraus family sends the input reference state to `τ`, then the
complex-rotated family sends the reference power `σ^(1 + 2 Re z)` to
`τ^(1 + 2 Re z)`.  At the real interpolation point
`z = (1 - α)/(2α)`, this specializes to the `σ^(1/α) ↦ τ^(1/α)` endpoint.
-/
theorem sandwichedRenyiRotatedKrausComplex_apply_referencePower
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix) (z : ℂ) :
    MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K z)
        (CFC.rpow σ.matrix (1 + 2 * z.re)) =
      CFC.rpow τ.matrix (1 + 2 * z.re) := by
  let T : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ z
  let S : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-z)
  have hSσ :
      S * CFC.rpow σ.matrix (1 + 2 * z.re) * star S = σ.matrix := by
    have h :=
      cMatrixPosDefComplexPower_mul_rpow_mul_star hσ (-z) (1 + 2 * z.re)
    have hexp : 1 + 2 * z.re + 2 * (-z).re = (1 : ℝ) := by
      simp
    rw [hexp] at h
    have hpow_one : CFC.rpow σ.matrix (1 : ℝ) = σ.matrix :=
      CFC.rpow_one σ.matrix
        (ha := Matrix.nonneg_iff_posSemidef.mpr hσ.posSemidef)
    simpa [S] using h.trans hpow_one
  have hTτ :
      T * τ.matrix * star T = CFC.rpow τ.matrix (1 + 2 * z.re) := by
    have h := cMatrixPosDefComplexPower_mul_rpow_mul_star hτ z (1 : ℝ)
    have hpow_one : CFC.rpow τ.matrix (1 : ℝ) = τ.matrix :=
      CFC.rpow_one τ.matrix
        (ha := Matrix.nonneg_iff_posSemidef.mpr hτ.posSemidef)
    rw [hpow_one] at h
    simpa [T, add_comm] using h
  calc
    MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K z)
        (CFC.rpow σ.matrix (1 + 2 * z.re)) =
        T * MatrixMap.ofKraus K
            (S * CFC.rpow σ.matrix (1 + 2 * z.re) * star S) * star T := by
          exact MatrixMap.ofKraus_conjugated_apply K T S

              (CFC.rpow σ.matrix (1 + 2 * z.re))
    _ = T * MatrixMap.ofKraus K σ.matrix * star T := by rw [hSσ]
    _ = T * τ.matrix * star T := by rw [hτK]
    _ = CFC.rpow τ.matrix (1 + 2 * z.re) := hTτ

/-- Unital endpoint for the local complex rotated family.

For the current convention `L_z = τ^z K σ^{-z}`, the Beigi `p = ∞` endpoint is
the vertical line `Re z = -1/2`: the reference orbit sends `σ^(1+2 Re z)` to
`τ^(1+2 Re z)`, hence sends `1` to `1` on that boundary. -/
theorem sandwichedRenyiRotatedKrausComplex_isUnital_of_re_eq_neg_half
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K z)
      (1 : CMatrix a) = (1 : CMatrix b) := by
  have h :=
    sandwichedRenyiRotatedKrausComplex_apply_referencePower
      σ hσ τ hτ K hτK z
  have hexp : 1 + 2 * z.re = (0 : ℝ) := by
    rw [hz]
    ring
  have hσpow :
      CFC.rpow σ.matrix (1 + 2 * z.re) = (1 : CMatrix a) := by
    rw [hexp]
    exact CFC.rpow_zero σ.matrix
      (ha := Matrix.nonneg_iff_posSemidef.mpr hσ.posSemidef)
  have hτpow :
      CFC.rpow τ.matrix (1 + 2 * z.re) = (1 : CMatrix b) := by
    rw [hexp]
    exact CFC.rpow_zero τ.matrix
      (ha := Matrix.nonneg_iff_posSemidef.mpr hτ.posSemidef)
  rwa [hσpow, hτpow] at h

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm contraction on the `Re z = -1/2` endpoint of the local Beigi
interpolation family.

For the convention `L_z = τ^z K σ^{-z}`, this is the `p = ∞` boundary: the
previous lemma proves the endpoint map is unital, and finite-dimensional
Kadison-Schwarz gives contraction on the matrix unit ball. -/
theorem sandwichedRenyiRotatedKrausComplex_opNorm_contract_of_re_eq_neg_half
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ))
    {X : CMatrix a} (hX : Matrix.conjTranspose X * X ≤ 1) :
    ‖MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K z) X‖ ≤
      (1 : ℝ) := by
  exact MatrixMap.opNorm_contract_ofKraus_of_unital_on_unitBall
    (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K z)
    (sandwichedRenyiRotatedKrausComplex_isUnital_of_re_eq_neg_half
      σ hσ τ hτ K hτK hz)
    hX

open scoped Matrix.Norms.L2Operator in
/-- Beigi `p = ∞` endpoint for the normalized source-faithful weighted map,
stated as an operator-norm contraction.

The proof factors the analytic boundary map through the real `z = -1/2`
unital Kraus endpoint and imaginary reference rotations, all of which are
operator contractions. -/
theorem sandwichedRenyiWeightedMapComplex_normalizedBeigi_scaled_opNorm_le_of_re_eq_neg_half
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    {A : CMatrix a} (hA : A.PosDef) (α C : ℝ) (hCpos : 0 < C)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    ‖((C : ℂ)⁻¹) •
        sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C z)‖ ≤
      (1 : ℝ) := by
  let X0 : CMatrix a :=
    ((C : ℂ)⁻¹) • sandwichedRenyiBeigiNormalizedInputPath A hA α C z
  let u : ℂ := z + ((1 / 2 : ℝ) : ℂ)
  let Uτ : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ u
  let Uσ : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-u)
  let M : CMatrix b :=
    MatrixMap.ofKraus
      (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K
        (((-(1 / 2 : ℝ)) : ℝ) : ℂ))
      (Uσ * X0 * Uσ)
  have hu_re : u.re = 0 := by
    simp [u, hz]
  have hneg_u_re : (-u).re = 0 := by
    simp [hu_re]
  have hUτ : ‖Uτ‖ ≤ (1 : ℝ) :=
    MatrixMap.cMatrix_l2OperatorNorm_le_one_of_conjTranspose_mul_self_le_one Uτ
      (cMatrixPosDefComplexPower_contraction_of_re_eq_zero hτ hu_re)
  have hX0 :
      Matrix.conjTranspose X0 * X0 ≤ (1 : CMatrix a) := by
    simpa [X0] using
      sandwichedRenyiBeigiNormalizedInputPath_scaled_contraction_of_re_eq_neg_half
        hA α C hCpos hz
  have hV :
      Matrix.conjTranspose (Uσ * X0 * Uσ) * (Uσ * X0 * Uσ) ≤
        (1 : CMatrix a) :=
    cMatrixPosDefComplexPower_mul_mul_contraction_of_re_eq_zero
      hσ hneg_u_re hX0
  have hz0 : (((( -(1 / 2 : ℝ)) : ℝ) : ℂ)).re = -(1 / 2 : ℝ) := by
    norm_num
  have hMnorm : ‖M‖ ≤ (1 : ℝ) := by
    simpa [M] using
      sandwichedRenyiRotatedKrausComplex_opNorm_contract_of_re_eq_neg_half
        σ hσ τ hτ K hτK hz0 hV
  have hlinear :
      ((C : ℂ)⁻¹) •
          sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
            (sandwichedRenyiBeigiNormalizedInputPath A hA α C z) =
        sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z X0 := by
    simp [X0]
  have hfactor :
      sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z X0 =
        Uτ * M * Uτ := by
    simpa [u, Uτ, Uσ, M] using
      sandwichedRenyiWeightedMapComplex_eq_imaginary_conj_of_re_eq_neg_half
        σ hσ τ hτ K z X0
  calc
    ‖((C : ℂ)⁻¹) •
        sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C z)‖ =
        ‖sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z X0‖ := by
          rw [hlinear]
    _ = ‖Uτ * M * Uτ‖ := by rw [hfactor]
    _ ≤ ‖Uτ‖ * (‖M‖ * ‖Uτ‖) := by
          calc
            ‖Uτ * M * Uτ‖ ≤ ‖Uτ * M‖ * ‖Uτ‖ := norm_mul_le _ _
            _ ≤ (‖Uτ‖ * ‖M‖) * ‖Uτ‖ := by
                  exact mul_le_mul_of_nonneg_right (norm_mul_le Uτ M) (norm_nonneg Uτ)
            _ = ‖Uτ‖ * (‖M‖ * ‖Uτ‖) := by ring
    _ ≤ (1 : ℝ) := by
          have hMU : ‖M‖ * ‖Uτ‖ ≤ (1 : ℝ) * (1 : ℝ) :=
            mul_le_mul hMnorm hUτ (norm_nonneg Uτ) zero_le_one
          have hprod : ‖Uτ‖ * (‖M‖ * ‖Uτ‖) ≤ (1 : ℝ) * (1 : ℝ) :=
            mul_le_mul hUτ (by simpa using hMU)
              (mul_nonneg (norm_nonneg M) (norm_nonneg Uτ)) zero_le_one
          simpa using hprod

/-- Beigi `p = ∞` endpoint in the matrix unit-ball form used by the local
trace-norm variational handoff. -/
theorem sandwichedRenyiWeightedMapComplex_normalizedBeigi_scaled_contraction_of_re_eq_neg_half
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    {A : CMatrix a} (hA : A.PosDef) (α C : ℝ) (hCpos : 0 < C)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    Matrix.conjTranspose (((C : ℂ)⁻¹) •
        sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C z)) *
      (((C : ℂ)⁻¹) •
        sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C z)) ≤ 1 := by
  exact MatrixMap.cMatrix_conjTranspose_mul_self_le_one_of_l2OperatorNorm_le_one _
    (sandwichedRenyiWeightedMapComplex_normalizedBeigi_scaled_opNorm_le_of_re_eq_neg_half
      σ hσ τ hτ K hτK hA α C hCpos hz)

end State

end

end QIT
end


