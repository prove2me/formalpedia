-- Prove2me | Definitions.hex_76.hex_cc.Def_ECQit05
-- name    : ECQit05
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:18:33.158349+00:00
-- url     : https://prove2.me/theorems/76ccfd13-d013-5176-9f48-8073645ebe2a
-- title:
--   Rényi trace functionals and relative entropy
-- statement:
--   For a state $\rho$ and positive semidefinite reference $\sigma$, the sandwiched Rényi trace functional is $\mathrm{Tr}[(\sigma^{(1-\alpha)/(2\alpha)}\rho\sigma^{(1-\alpha)/(2\alpha)})^\alpha]$. The spectral identities and trace-norm estimates here are used to bound it under a channel and pass to relative entropy at order one.
-- source:
--   QuAIR Team, Lean-QIT, Apache 2.0. Selected proofs adapted to Lean 4.33.1. https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/RenyiDPI/Domain.lean

import Definitions.hex_f7.hex_aa.Def_ECQit04
import Definitions.hex_89.hex_f2.Def_ECQit03

/-
Copyright (c) 2026 QuAIR.
Released under the Apache 2.0 license.
Authors: QuAIR Team
Adapted from QuAIR/Lean-QIT c1d59b133b56e3d79efb11ee46a728d290f761f5
with compatibility changes from 8a931d4bda61ba503cfc0728704cfef5dedf2cff.
Selected results grouped for Lean 4.33.1. The original theorem names are retained.
-/

/- QIT.Information.Renyi.Renyi -/
section
open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private theorem renyi_cMatrix_rpow_posSemidef (A : CMatrix a) (s : ℝ) :
    (CFC.rpow A s).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := s))

theorem cMatrix_rpow_posDef_of_posDef {A : CMatrix a} (hA : A.PosDef) (s : ℝ) :
    (CFC.rpow A s).PosDef := by
  change (A ^ s).PosDef
  rw [CFC.rpow_eq_cfc_real (a := A) (y := s)
    (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)]
  rw [hA.isHermitian.cfc_eq]
  rw [Matrix.IsHermitian.cfc]
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (hA.isHermitian.eigenvectorUnitary : CMatrix a))]
  rw [Matrix.posDef_diagonal_iff]
  intro i
  have hr : 0 < hA.isHermitian.eigenvalues i ^ s :=
    Real.rpow_pos_of_pos (hA.eigenvalues_pos i) s
  show 0 < ((hA.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)
  exact_mod_cast hr

namespace Classical

end Classical

namespace State

/-- Normalize a positive-definite reference matrix into a density state. -/
def stateOfPosDefReference [Nonempty a] (σ : CMatrix a) (hσ : σ.PosDef) : State a where
  matrix := (σ.trace.re)⁻¹ • σ
  pos := by
    have htr_pos : 0 < σ.trace.re :=
      (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hσ)).1
    exact Matrix.PosSemidef.smul hσ.posSemidef
      (inv_nonneg.mpr (le_of_lt htr_pos))
  trace_eq_one := by
    have htr_pos : 0 < σ.trace.re :=
      (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hσ)).1
    have htr_im : σ.trace.im = 0 :=
      (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hσ)).2.symm
    rw [Matrix.trace_smul]
    apply Complex.ext
    · simp [Complex.real_smul, ne_of_gt htr_pos]
    · simp [Complex.real_smul, htr_im]

/-- The normalized state associated to a positive-definite reference remains
positive definite. -/
theorem stateOfPosDefReference_posDef [Nonempty a] (σ : CMatrix a)
    (hσ : σ.PosDef) :
    (stateOfPosDefReference σ hσ).matrix.PosDef := by
  have htr_pos : 0 < σ.trace.re :=
    (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hσ)).1
  simpa [stateOfPosDefReference] using Matrix.PosDef.smul hσ (inv_pos.mpr htr_pos)

/-- Real powers of density matrices are positive semidefinite. -/
theorem rpowMatrix_posSemidef (ρ : State a) (s : ℝ) :
    (CFC.rpow ρ.matrix s).PosSemidef :=
  renyi_cMatrix_rpow_posSemidef ρ.matrix s

/-- The positive semidefinite inner operator
`σ^((1-α)/(2α)) ρ σ^((1-α)/(2α))` appearing in the sandwiched Renyi
divergence. -/
def sandwichedRenyiInner (ρ σ : State a) (α : ℝ) : CMatrix a :=
  let s := (1 - α) / (2 * α)
  let C := CFC.rpow σ.matrix s
  C * ρ.matrix * C

/-- The positive-reference inner operator
`σ^((1-α)/(2α)) ρ σ^((1-α)/(2α))` for a non-normalized matrix reference. -/
def sandwichedRenyiReferenceInner (ρ : State a) (σ : CMatrix a) (α : ℝ) :
    CMatrix a :=
  let s := (1 - α) / (2 * α)
  let C := CFC.rpow σ s
  C * ρ.matrix * C

/-- Matrix-level sandwiched Renyi `Q` functional
`Q_α(ρ, σ) = Tr[(σ^r ρ σ^r)^α]`, `r = (1 - α) / (2α)`.

Unlike `sandwichedRenyi`, this helper is intentionally stated at the matrix
level and only uses positive matrix powers in the low-`α` range
`1 / 2 < α < 1`.  The PSD witnesses document the intended domain; the
definition itself is proof-irrelevant and keeps the trace-power expression
available for singular Stinespring lifts. -/
def sandwichedRenyiQ
    (ρ σ : CMatrix a) (_hρ : ρ.PosSemidef) (_hσ : σ.PosSemidef)
    (α : ℝ) : ℝ :=
  let s := (1 - α) / (2 * α)
  let C := CFC.rpow σ s
  (CFC.rpow (C * ρ * C) α).trace.re

/-- The sandwiched Renyi inner operator is positive semidefinite. -/
theorem sandwichedRenyiInner_posSemidef (ρ σ : State a) (α : ℝ) :
    (sandwichedRenyiInner ρ σ α).PosSemidef := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix a := CFC.rpow σ.matrix s
  have hC : C.PosSemidef := by
    simpa [C] using σ.rpowMatrix_posSemidef s
  have hCstar : star C = C := hC.isHermitian.eq
  have hinner : (star C * ρ.matrix * C).PosSemidef :=
    Matrix.PosSemidef.conjTranspose_mul_mul_same ρ.pos C
  rw [hCstar] at hinner
  simpa [sandwichedRenyiInner, s, C] using hinner

/-- The matrix-reference sandwiched Renyi inner operator is positive
semidefinite whenever the reference matrix is PSD. -/
theorem sandwichedRenyiReferenceInner_posSemidef
    (ρ : State a) {σ : CMatrix a} (_hσ : σ.PosSemidef) (α : ℝ) :
    (sandwichedRenyiReferenceInner ρ σ α).PosSemidef := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix a := CFC.rpow σ s
  have hC : C.PosSemidef := by
    simpa [C] using renyi_cMatrix_rpow_posSemidef σ s
  have hCstar : star C = C := hC.isHermitian.eq
  have hinner : (star C * ρ.matrix * C).PosSemidef :=
    Matrix.PosSemidef.conjTranspose_mul_mul_same ρ.pos C
  rw [hCstar] at hinner
  simpa [sandwichedRenyiReferenceInner, s, C] using hinner

/-- A normalized quantum state has a nonzero density matrix. -/
theorem matrix_ne_zero (ρ : State a) : ρ.matrix ≠ 0 := by
  intro hzero
  have htrace := ρ.trace_eq_one
  rw [hzero] at htrace
  norm_num at htrace

/-- With a positive-definite matrix reference, the matrix-reference sandwiched
Renyi inner operator is nonzero for every normalized state.

This removes an unnecessary full-rank assumption on the state side in
high-`α` support-domain arguments: the reference power is invertible, so
`σ^s ρ σ^s = 0` would force the state matrix itself to be zero. -/
theorem sandwichedRenyiReferenceInner_ne_zero_of_reference_posDef
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosDef) (α : ℝ) :
    sandwichedRenyiReferenceInner ρ σ α ≠ 0 := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix a := CFC.rpow σ s
  have hC : C.PosDef := by
    simpa [C] using cMatrix_rpow_posDef_of_posDef hσ s
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have hleft : C⁻¹ * C = (1 : CMatrix a) := Matrix.nonsing_inv_mul C hCdet
  have hright : C * C⁻¹ = (1 : CMatrix a) := Matrix.mul_nonsing_inv C hCdet
  intro hzero
  have hzero' : C⁻¹ * (C * ρ.matrix * C) * C⁻¹ = 0 := by
    rw [show C * ρ.matrix * C = 0 by
      simpa [sandwichedRenyiReferenceInner, s, C] using hzero]
    simp
  have hρzero : ρ.matrix = 0 := by
    calc
      ρ.matrix = (1 : CMatrix a) * ρ.matrix * (1 : CMatrix a) := by simp
      _ = (C⁻¹ * C) * ρ.matrix * (C * C⁻¹) := by rw [hleft, hright]
      _ = C⁻¹ * (C * ρ.matrix * C) * C⁻¹ := by noncomm_ring
      _ = 0 := hzero'
  exact ρ.matrix_ne_zero hρzero

/-- A positive-definite matrix reference gives a strictly positive
matrix-reference sandwiched power trace, without requiring the state itself to
be full-rank. -/
theorem sandwichedRenyiReferenceInner_psdTracePower_pos_of_reference_posDef
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosDef) (α : ℝ) :
    0 <
      psdTracePower (sandwichedRenyiReferenceInner ρ σ α)
        (sandwichedRenyiReferenceInner_posSemidef ρ hσ.posSemidef α) α :=
  psdTracePower_pos_of_ne_zero
    (sandwichedRenyiReferenceInner ρ σ α)
    (sandwichedRenyiReferenceInner_posSemidef ρ hσ.posSemidef α)
    (sandwichedRenyiReferenceInner_ne_zero_of_reference_posDef ρ hσ α)

/-- A positive-definite state reference gives a strictly positive sandwiched
power trace, without requiring the input state itself to be full-rank. -/
theorem sandwichedRenyiInner_psdTracePower_pos_of_reference_posDef
    (ρ σ : State a) (hσ : σ.matrix.PosDef) (α : ℝ) :
    0 <
      psdTracePower (sandwichedRenyiInner ρ σ α)
        (sandwichedRenyiInner_posSemidef ρ σ α) α := by
  simpa [sandwichedRenyiInner, sandwichedRenyiReferenceInner] using
    sandwichedRenyiReferenceInner_psdTracePower_pos_of_reference_posDef
      ρ (σ := σ.matrix) hσ α

/-- Scaling the matrix reference scales the sandwiched inner operator by the
two reference-side power factors. -/
theorem sandwichedRenyiReferenceInner_real_smul_reference
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) (α : ℝ) :
    let s : ℝ := (1 - α) / (2 * α)
    sandwichedRenyiReferenceInner ρ (lambda • σ : CMatrix a) α =
      ((lambda ^ s * lambda ^ s : ℝ) •
        sandwichedRenyiReferenceInner ρ σ α : CMatrix a) := by
  intro s
  unfold sandwichedRenyiReferenceInner
  change
    CFC.rpow (lambda • σ : CMatrix a) s * ρ.matrix *
        CFC.rpow (lambda • σ : CMatrix a) s =
      ((lambda ^ s * lambda ^ s : ℝ) •
        (CFC.rpow σ s * ρ.matrix * CFC.rpow σ s) : CMatrix a)
  rw [cMatrix_rpow_real_smul_posSemidef_schatten hσ hlambda]
  simp [smul_smul, mul_assoc]

/-- Trace-power form of reference scaling for the matrix-reference sandwiched
inner operator. -/
theorem sandwichedRenyiReferenceInner_psdTracePower_real_smul_reference
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) (α : ℝ) :
    let s : ℝ := (1 - α) / (2 * α)
    psdTracePower
        (sandwichedRenyiReferenceInner ρ (lambda • σ : CMatrix a) α)
        (sandwichedRenyiReferenceInner_posSemidef ρ
          (Matrix.PosSemidef.smul hσ hlambda) α)
        α =
      ((lambda ^ s * lambda ^ s) ^ α) *
        psdTracePower
          (sandwichedRenyiReferenceInner ρ σ α)
          (sandwichedRenyiReferenceInner_posSemidef ρ hσ α)
          α := by
  intro s
  have hfactor_nonneg : 0 ≤ lambda ^ s * lambda ^ s :=
    mul_nonneg (Real.rpow_nonneg hlambda s) (Real.rpow_nonneg hlambda s)
  unfold psdTracePower
  rw [sandwichedRenyiReferenceInner_real_smul_reference ρ hσ hlambda α]
  rw [cMatrix_rpow_real_smul_posSemidef_schatten
    (sandwichedRenyiReferenceInner_posSemidef ρ hσ α) hfactor_nonneg]
  rw [Matrix.trace_smul]
  simp

end State

end

end QIT
end

/- QIT.Information.BinaryHypothesisTest.Spectral -/
section
namespace QIT

universe u v

noncomputable section

open scoped ComplexOrder MatrixOrder NNReal ENNReal Topology
open Filter _root_.Matrix Polynomial

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

namespace BinaryHypothesisTest

/-- Spectral probability weight of a state eigenvector. -/
def stateSpectralWeight (rho : State a) (x : a) : ℝ≥0 :=
  ⟨rho.pos.isHermitian.eigenvalues x, rho.pos.eigenvalues_nonneg x⟩

/-- Spectral weights of a density state sum to one. -/
theorem stateSpectralWeight_sum (rho : State a) :
    ∑ x : a, stateSpectralWeight rho x = 1 := by
  apply NNReal.eq
  apply Complex.ofReal_injective
  have htrace :
      (∑ x : a, ((rho.pos.isHermitian.eigenvalues x : ℝ) : ℂ)) = 1 := by
    exact rho.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans rho.trace_eq_one
  rw [show ((∑ x : a, stateSpectralWeight rho x : ℝ≥0) : ℝ) =
      ∑ x : a, ((stateSpectralWeight rho x : ℝ≥0) : ℝ) from NNReal.coe_sum _ _]
  simp only [stateSpectralWeight, Complex.ofReal_sum]
  exact htrace

/-- Product eigenbasis unitary for the product of the two marginals of a
bipartite state. -/
def productMarginalEigenvectorUnitary
    (rhoAB : State (Prod a b)) : Matrix.unitaryGroup (Prod a b) ℂ :=
  let UA : Matrix.unitaryGroup a ℂ :=
    rhoAB.marginalA.pos.isHermitian.eigenvectorUnitary
  let UB : Matrix.unitaryGroup b ℂ :=
    rhoAB.marginalB.pos.isHermitian.eigenvectorUnitary
  ⟨Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b),
    Matrix.kronecker_mem_unitary UA.2 UB.2⟩

/-- Transition from the eigenbasis of `rhoAB` to the product eigenbasis of its
marginals. -/
def productMarginalNussbaumSzkolaTransitionUnitary
    (rhoAB : State (Prod a b)) : Matrix.unitaryGroup (Prod a b) ℂ :=
  rhoAB.pos.isHermitian.eigenvectorUnitary⁻¹ *
    productMarginalEigenvectorUnitary rhoAB

/-- Product-marginal Nussbaum--Szkola overlap
`|<rhoAB_x|rhoA_i tensor rhoB_j>|^2`. -/
def productMarginalNussbaumSzkolaOverlap
    (rhoAB : State (Prod a b)) (x y : Prod a b) : NNReal :=
  ⟨Complex.normSq
    ((productMarginalNussbaumSzkolaTransitionUnitary rhoAB : CMatrix (Prod a b)) x y),
    Complex.normSq_nonneg _⟩

theorem productMarginalNussbaumSzkolaOverlap_row_sum
    (rhoAB : State (Prod a b)) (x : Prod a b) :
    ∑ y : Prod a b, productMarginalNussbaumSzkolaOverlap rhoAB x y = 1 := by
  apply NNReal.eq
  rw [show ((∑ y : Prod a b, productMarginalNussbaumSzkolaOverlap rhoAB x y : ℝ≥0) : ℝ) =
      ∑ y : Prod a b, ((productMarginalNussbaumSzkolaOverlap rhoAB x y : ℝ≥0) : ℝ)
        from NNReal.coe_sum _ _]
  simp only [productMarginalNussbaumSzkolaOverlap]
  exact unitary_row_normSq_sum
    (productMarginalNussbaumSzkolaTransitionUnitary rhoAB) x

theorem productMarginalNussbaumSzkolaOverlap_col_sum
    (rhoAB : State (Prod a b)) (y : Prod a b) :
    ∑ x : Prod a b, productMarginalNussbaumSzkolaOverlap rhoAB x y = 1 := by
  apply NNReal.eq
  rw [show ((∑ x : Prod a b, productMarginalNussbaumSzkolaOverlap rhoAB x y : ℝ≥0) : ℝ) =
      ∑ x : Prod a b, ((productMarginalNussbaumSzkolaOverlap rhoAB x y : ℝ≥0) : ℝ)
        from NNReal.coe_sum _ _]
  simp only [productMarginalNussbaumSzkolaOverlap]
  exact unitary_col_normSq_sum
    (productMarginalNussbaumSzkolaTransitionUnitary rhoAB) y

/-- Spectral weights of a product of the two marginals, expressed in the
explicit product marginal eigenbasis. -/
def productMarginalSpectralWeight
    (rhoAB : State (Prod a b)) (y : Prod a b) : NNReal :=
  stateSpectralWeight rhoAB.marginalA y.1 *
    stateSpectralWeight rhoAB.marginalB y.2

theorem productMarginalSpectralWeight_sum
    (rhoAB : State (Prod a b)) :
    ∑ y : Prod a b, productMarginalSpectralWeight rhoAB y = 1 := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : a, ∑ y : b,
        stateSpectralWeight rhoAB.marginalA x *
          stateSpectralWeight rhoAB.marginalB y)
        =
      ∑ x : a, stateSpectralWeight rhoAB.marginalA x *
        (∑ y : b, stateSpectralWeight rhoAB.marginalB y) := by
        simp [Finset.mul_sum]
    _ = ∑ x : a, stateSpectralWeight rhoAB.marginalA x := by
        simp [stateSpectralWeight_sum]
    _ = 1 := stateSpectralWeight_sum rhoAB.marginalA

/-- The product of the two marginals is diagonalized by the explicit tensor
product of the marginal eigenbases. -/
theorem productMarginal_matrix_eq_productEigenbasis_diagonal
    (rhoAB : State (Prod a b)) :
    (rhoAB.marginalA.prod rhoAB.marginalB).matrix =
      (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b)) *
        Matrix.diagonal
          (fun y : Prod a b =>
            (((productMarginalSpectralWeight rhoAB y : NNReal) : ℝ) : ℂ)) *
        star (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b)) := by
  classical
  let UA : Matrix.unitaryGroup a ℂ :=
    rhoAB.marginalA.pos.isHermitian.eigenvectorUnitary
  let UB : Matrix.unitaryGroup b ℂ :=
    rhoAB.marginalB.pos.isHermitian.eigenvectorUnitary
  have hA :
      rhoAB.marginalA.matrix =
        (UA : CMatrix a) *
          Matrix.diagonal
            (fun x : a => (((stateSpectralWeight rhoAB.marginalA x : NNReal) : ℝ) : ℂ)) *
          star (UA : CMatrix a) := by
    have hspec := rhoAB.marginalA.pos.isHermitian.spectral_theorem
    rw [show (RCLike.ofReal ∘ rhoAB.marginalA.pos.isHermitian.eigenvalues) =
          (fun i => ((rhoAB.marginalA.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl]
      at hspec
    show rhoAB.marginalA.matrix =
      (UA : CMatrix a) *
        (Matrix.diagonal fun x : a =>
          ((rhoAB.marginalA.pos.isHermitian.eigenvalues x : ℝ) : ℂ)) *
        star (UA : CMatrix a)
    simpa [UA, Unitary.conjStarAlgAut_apply] using hspec

  have hB :
      rhoAB.marginalB.matrix =
        (UB : CMatrix b) *
          Matrix.diagonal
            (fun y : b => (((stateSpectralWeight rhoAB.marginalB y : NNReal) : ℝ) : ℂ)) *
          star (UB : CMatrix b) := by
    have hspec := rhoAB.marginalB.pos.isHermitian.spectral_theorem
    rw [show (RCLike.ofReal ∘ rhoAB.marginalB.pos.isHermitian.eigenvalues) =
          (fun i => ((rhoAB.marginalB.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl]
      at hspec
    show rhoAB.marginalB.matrix =
      (UB : CMatrix b) *
        (Matrix.diagonal fun y : b =>
          ((rhoAB.marginalB.pos.isHermitian.eigenvalues y : ℝ) : ℂ)) *
        star (UB : CMatrix b)
    simpa [UB, Unitary.conjStarAlgAut_apply] using hspec

  change Matrix.kronecker rhoAB.marginalA.matrix rhoAB.marginalB.matrix =
    (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b)) *
      Matrix.diagonal
        (fun y : Prod a b =>
          (((productMarginalSpectralWeight rhoAB y : NNReal) : ℝ) : ℂ)) *
      star (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b))
  rw [hA, hB]
  simp [productMarginalEigenvectorUnitary, productMarginalSpectralWeight, UA, UB,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal,
    Matrix.mul_assoc]

/-- Product-marginal Nussbaum--Szkola model.  Its second spectral basis is the
explicit tensor-product eigenbasis of `rhoAB.marginalA.prod rhoAB.marginalB`,
so the endpoint KL can be identified directly with entropy-form mutual
information. -/
def productMarginalNussbaumSzkolaModel
    (rhoAB : State (Prod a b)) :
    ClassicalBinaryModel ((Prod a b) × (Prod a b)) where
  p xy :=
    stateSpectralWeight rhoAB xy.1 *
      productMarginalNussbaumSzkolaOverlap rhoAB xy.1 xy.2
  q xy :=
    productMarginalSpectralWeight rhoAB xy.2 *
      productMarginalNussbaumSzkolaOverlap rhoAB xy.1 xy.2
  p_sum := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ x : Prod a b, ∑ y : Prod a b,
          stateSpectralWeight rhoAB x *
            productMarginalNussbaumSzkolaOverlap rhoAB x y)
          =
        ∑ x : Prod a b, stateSpectralWeight rhoAB x *
          (∑ y : Prod a b, productMarginalNussbaumSzkolaOverlap rhoAB x y) := by
          simp [Finset.mul_sum]
      _ = ∑ x : Prod a b, stateSpectralWeight rhoAB x := by
          simp [productMarginalNussbaumSzkolaOverlap_row_sum]
      _ = 1 := stateSpectralWeight_sum rhoAB
  q_sum := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ x : Prod a b, ∑ y : Prod a b,
          productMarginalSpectralWeight rhoAB y *
            productMarginalNussbaumSzkolaOverlap rhoAB x y)
          =
        ∑ y : Prod a b, ∑ x : Prod a b,
          productMarginalSpectralWeight rhoAB y *
            productMarginalNussbaumSzkolaOverlap rhoAB x y := by
          rw [Finset.sum_comm]
      _ =
        ∑ y : Prod a b, productMarginalSpectralWeight rhoAB y *
          (∑ x : Prod a b, productMarginalNussbaumSzkolaOverlap rhoAB x y) := by
          simp [Finset.mul_sum]
      _ = ∑ y : Prod a b, productMarginalSpectralWeight rhoAB y := by
          simp [productMarginalNussbaumSzkolaOverlap_col_sum]
      _ = 1 := productMarginalSpectralWeight_sum rhoAB

/-- The product-marginal Nussbaum--Szkola `p` distribution is supported by
its `q` distribution. -/
theorem productMarginalNussbaumSzkolaModel_p_supportedBy_q
    (rhoAB : State (Prod a b)) :
    (productMarginalNussbaumSzkolaModel rhoAB).pDistribution.SupportedBy
      (productMarginalNussbaumSzkolaModel rhoAB).q := by
  classical
  intro xy hp
  rcases xy with ⟨x, y⟩
  by_contra hq
  have hq_zero :
      (productMarginalNussbaumSzkolaModel rhoAB).q (x, y) = 0 := hq
  have hp_nonzero :
      (productMarginalNussbaumSzkolaModel rhoAB).p (x, y) ≠ 0 := hp
  have hweight_or_overlap :
      productMarginalSpectralWeight rhoAB y = 0 ∨
        productMarginalNussbaumSzkolaOverlap rhoAB x y = 0 := by
    simpa [productMarginalNussbaumSzkolaModel, mul_eq_zero] using hq_zero
  rcases hweight_or_overlap with hweight_zero | hoverlap_zero
  · let Urho : Matrix.unitaryGroup (Prod a b) ℂ :=
      rhoAB.pos.isHermitian.eigenvectorUnitary
    let Uprod : Matrix.unitaryGroup (Prod a b) ℂ :=
      productMarginalEigenvectorUnitary rhoAB
    let sigma : State (Prod a b) := rhoAB.marginalA.prod rhoAB.marginalB
    let Dprod : CMatrix (Prod a b) :=
      Matrix.diagonal
        (fun i : Prod a b =>
          (((productMarginalSpectralWeight rhoAB i : NNReal) : ℝ) : ℂ))
    have hsigma_spec :
        sigma.matrix = (Uprod : CMatrix (Prod a b)) * Dprod *
          star (Uprod : CMatrix (Prod a b)) := by
      simpa [sigma, Uprod, Dprod] using
        productMarginal_matrix_eq_productEigenbasis_diagonal rhoAB
    have hsigma_mul :
        sigma.matrix * (Uprod : CMatrix (Prod a b)) =
          (Uprod : CMatrix (Prod a b)) * Dprod := by
      rw [hsigma_spec]
      calc
        ((Uprod : CMatrix (Prod a b)) * Dprod *
            star (Uprod : CMatrix (Prod a b))) *
            (Uprod : CMatrix (Prod a b))
            =
          (Uprod : CMatrix (Prod a b)) * Dprod *
            (star (Uprod : CMatrix (Prod a b)) *
              (Uprod : CMatrix (Prod a b))) := by
            noncomm_ring
        _ = (Uprod : CMatrix (Prod a b)) * Dprod := by
            rw [Unitary.coe_star_mul_self]
            simp
    have hsigma_col :
        ∀ k, (sigma.matrix * (Uprod : CMatrix (Prod a b))) k y = 0 := by
      intro k
      rw [hsigma_mul]
      simp [Dprod, Matrix.mul_apply, Matrix.diagonal, hweight_zero]
    let v : Prod a b → ℂ := fun i => (Uprod : CMatrix (Prod a b)) i y
    have hsigma_v : sigma.matrix.mulVec v = 0 := by
      ext k
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hsigma_col k
    have hrho_v : rhoAB.matrix.mulVec v = 0 :=
      rhoAB.matrix_supports_prod_marginals v (by simpa [sigma] using hsigma_v)
    have hrho_col :
        ∀ k, (rhoAB.matrix * (Uprod : CMatrix (Prod a b))) k y = 0 := by
      intro k
      have hk := congrFun hrho_v k
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hk
    have hleft :
        (star (Urho : CMatrix (Prod a b)) * rhoAB.matrix *
          (Uprod : CMatrix (Prod a b))) x y = 0 := by
      rw [Matrix.mul_assoc]
      simp [Matrix.mul_apply, hrho_col]
    let T : CMatrix (Prod a b) :=
      star (Urho : CMatrix (Prod a b)) * (Uprod : CMatrix (Prod a b))
    let Drho : CMatrix (Prod a b) :=
      Matrix.diagonal
        (fun i : Prod a b =>
          (((stateSpectralWeight rhoAB i : NNReal) : ℝ) : ℂ))
    have hrho_diag :
        rhoAB.matrix = (Urho : CMatrix (Prod a b)) * Drho *
          star (Urho : CMatrix (Prod a b)) := by
      have hspec := rhoAB.pos.isHermitian.spectral_theorem
      rw [show (RCLike.ofReal ∘ rhoAB.pos.isHermitian.eigenvalues) =
            (fun i => ((rhoAB.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
      show rhoAB.matrix = (Urho : CMatrix (Prod a b)) *
        (Matrix.diagonal fun i : Prod a b =>
          ((rhoAB.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) *
        star (Urho : CMatrix (Prod a b))
      simpa [Urho, Unitary.conjStarAlgAut_apply] using hspec

    have hleft_diag :
        (star (Urho : CMatrix (Prod a b)) * rhoAB.matrix *
          (Uprod : CMatrix (Prod a b))) x y =
          (((stateSpectralWeight rhoAB x : NNReal) : ℝ) : ℂ) * T x y := by
      have hmatrix :
          star (Urho : CMatrix (Prod a b)) * rhoAB.matrix *
            (Uprod : CMatrix (Prod a b)) =
              Drho * T := by
        rw [hrho_diag]
        dsimp [Drho, T]
        calc
          star (Urho : CMatrix (Prod a b)) *
              ((Urho : CMatrix (Prod a b)) * Drho *
                star (Urho : CMatrix (Prod a b))) *
                (Uprod : CMatrix (Prod a b))
              =
                (star (Urho : CMatrix (Prod a b)) *
                  (Urho : CMatrix (Prod a b))) *
                  (Drho * (star (Urho : CMatrix (Prod a b)) *
                    (Uprod : CMatrix (Prod a b)))) := by
                noncomm_ring
          _ = Drho *
                (star (Urho : CMatrix (Prod a b)) *
                  (Uprod : CMatrix (Prod a b)) ) := by
                rw [Unitary.coe_star_mul_self]
                simp
      have hentry := congrFun (congrFun hmatrix x) y
      simpa [Drho, T, Matrix.mul_apply, Matrix.diagonal] using hentry
    have hprod_zero :
        (((stateSpectralWeight rhoAB x : NNReal) : ℝ) : ℂ) * T x y = 0 := by
      rw [← hleft_diag]
      exact hleft
    have hp_zero :
        (productMarginalNussbaumSzkolaModel rhoAB).p (x, y) = 0 := by
      rcases mul_eq_zero.mp hprod_zero with hstate | htransition
      · have hstate_real : ((stateSpectralWeight rhoAB x : NNReal) : ℝ) = 0 :=
          Complex.ofReal_eq_zero.mp hstate
        have hstate_nn : stateSpectralWeight rhoAB x = 0 := by
          apply NNReal.eq
          simpa using hstate_real
        simp [productMarginalNussbaumSzkolaModel, hstate_nn]
      · have hoverlap_nn :
          productMarginalNussbaumSzkolaOverlap rhoAB x y = 0 := by
          have hT_entry :
              ((productMarginalNussbaumSzkolaTransitionUnitary rhoAB :
                CMatrix (Prod a b)) x y) = T x y := by
            simp [productMarginalNussbaumSzkolaTransitionUnitary, T, Urho, Uprod,
              Matrix.star_eq_conjTranspose]
          apply NNReal.eq
          change Complex.normSq
              ((productMarginalNussbaumSzkolaTransitionUnitary rhoAB :
                CMatrix (Prod a b)) x y) = 0
          rw [hT_entry, htransition]
          simp [Complex.normSq]
        simp [productMarginalNussbaumSzkolaModel, hoverlap_nn]
    exact hp_nonzero hp_zero
  · have hp_zero :
        (productMarginalNussbaumSzkolaModel rhoAB).p (x, y) = 0 := by
      simp [productMarginalNussbaumSzkolaModel, hoverlap_zero]
    exact hp_nonzero hp_zero

/-- The `p`-weighted transition probabilities, summed over the global
eigenbasis of `rhoAB`, give the diagonal of `rhoAB` in the product marginal
eigenbasis. -/
theorem productMarginalNussbaumSzkolaOverlap_weighted_col_sum_eq_productBasis_diag
    (rhoAB : State (Prod a b)) (y : Prod a b) :
    ∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ) =
      ((star (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b)) *
        rhoAB.matrix * (productMarginalEigenvectorUnitary rhoAB : CMatrix (Prod a b)))
          y y).re := by
  classical
  let Urho : Matrix.unitaryGroup (Prod a b) ℂ :=
    rhoAB.pos.isHermitian.eigenvectorUnitary
  let Uprod : Matrix.unitaryGroup (Prod a b) ℂ :=
    productMarginalEigenvectorUnitary rhoAB
  let D : CMatrix (Prod a b) :=
    Matrix.diagonal
      (fun x : Prod a b => (((stateSpectralWeight rhoAB x : NNReal) : ℝ) : ℂ))
  let T : CMatrix (Prod a b) :=
    star (Urho : CMatrix (Prod a b)) * (Uprod : CMatrix (Prod a b))
  have hrho :
      rhoAB.matrix = (Urho : CMatrix (Prod a b)) * D * star (Urho : CMatrix (Prod a b)) := by
    have hspec := rhoAB.pos.isHermitian.spectral_theorem
    rw [show (RCLike.ofReal ∘ rhoAB.pos.isHermitian.eigenvalues) =
          (fun i => ((rhoAB.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
    show rhoAB.matrix = (Urho : CMatrix (Prod a b)) *
      (Matrix.diagonal fun i : Prod a b =>
        ((rhoAB.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) *
      star (Urho : CMatrix (Prod a b))
    simpa [Urho, Unitary.conjStarAlgAut_apply] using hspec

  have hmatrix :
      star (Uprod : CMatrix (Prod a b)) * rhoAB.matrix *
          (Uprod : CMatrix (Prod a b)) =
        star T * D * T := by
    rw [hrho]
    dsimp [T]
    calc
      star (Uprod : CMatrix (Prod a b)) *
          ((Urho : CMatrix (Prod a b)) * D * star (Urho : CMatrix (Prod a b))) *
          (Uprod : CMatrix (Prod a b))
          =
        (star (Uprod : CMatrix (Prod a b)) * (Urho : CMatrix (Prod a b))) *
          D * (star (Urho : CMatrix (Prod a b)) * (Uprod : CMatrix (Prod a b))) := by
            noncomm_ring
      _ = star (star (Urho : CMatrix (Prod a b)) * (Uprod : CMatrix (Prod a b))) *
          D * (star (Urho : CMatrix (Prod a b)) * (Uprod : CMatrix (Prod a b))) := by
            simp [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  have hentry := congrFun (congrFun hmatrix y) y
  have hre := congrArg Complex.re hentry
  have hdiag :
      ((star T * D * T) y y).re =
        ∑ x : Prod a b,
          ((stateSpectralWeight rhoAB x : NNReal) : ℝ) * Complex.normSq (T x y) := by
    simp [D, Matrix.mul_apply, Matrix.diagonal,
      Matrix.star_eq_conjTranspose, Complex.normSq_apply,
      mul_left_comm, mul_comm]
  change
    ∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ) =
      ((star (Uprod : CMatrix (Prod a b)) * rhoAB.matrix *
        (Uprod : CMatrix (Prod a b))) y y).re
  rw [hre]
  rw [hdiag]
  refine Finset.sum_congr rfl ?_
  intro x _hx
  have hoverlap :
      ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ) =
        Complex.normSq (T x y) := by
    change Complex.normSq
        ((productMarginalNussbaumSzkolaTransitionUnitary rhoAB : CMatrix (Prod a b)) x y) =
      Complex.normSq (T x y)
    congr 1
  rw [hoverlap]

/-- The first marginal of the product-marginal Nussbaum--Szkola `p`
distribution is the spectral distribution of `rhoAB.marginalA`. -/
theorem productMarginalNussbaumSzkolaOverlap_weighted_fst_sum
    (rhoAB : State (Prod a b)) (i : a) :
    ∑ x : Prod a b, ∑ j : b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ) =
      ((stateSpectralWeight rhoAB.marginalA i : NNReal) : ℝ) := by
  classical
  let UA : Matrix.unitaryGroup a ℂ :=
    rhoAB.marginalA.pos.isHermitian.eigenvectorUnitary
  let UB : Matrix.unitaryGroup b ℂ :=
    rhoAB.marginalB.pos.isHermitian.eigenvectorUnitary
  let Uprod : Matrix.unitaryGroup (Prod a b) ℂ :=
    productMarginalEigenvectorUnitary rhoAB
  let M : CMatrix (Prod a b) :=
    star (Uprod : CMatrix (Prod a b)) * rhoAB.matrix * (Uprod : CMatrix (Prod a b))
  have hdiag_sum :
      ∑ j : b, (M (i, j) (i, j)).re =
        ((stateSpectralWeight rhoAB.marginalA i : NNReal) : ℝ) := by
    have hpt :=
      partialTraceB_local_unitary_conj (a := a) (b := b)
        rhoAB.matrix UA UB
    have hUprod :
        (Uprod : CMatrix (Prod a b)) =
          Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b) := by
      rfl
    have hptM :
        partialTraceB (a := a) (b := b) M =
          star (UA : CMatrix a) * rhoAB.marginalA.matrix * (UA : CMatrix a) := by
      simpa [M, Uprod, hUprod, State.marginalA_matrix] using hpt
    have hdiag :
        star (UA : CMatrix a) * rhoAB.marginalA.matrix * (UA : CMatrix a) =
          Matrix.diagonal
            (fun k : a => (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ)) := by
      have hspec := rhoAB.marginalA.pos.isHermitian.spectral_theorem
      have hρA :
          rhoAB.marginalA.matrix =
            (UA : CMatrix a) *
              Matrix.diagonal
                (fun k : a =>
                  (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ)) *
              star (UA : CMatrix a) := by
        rw [show (RCLike.ofReal ∘ rhoAB.marginalA.pos.isHermitian.eigenvalues) =
              (fun i => ((rhoAB.marginalA.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl]
          at hspec
        show rhoAB.marginalA.matrix =
          (UA : CMatrix a) *
            (Matrix.diagonal fun k : a =>
              ((rhoAB.marginalA.pos.isHermitian.eigenvalues k : ℝ) : ℂ)) *
            star (UA : CMatrix a)
        simpa [UA, Unitary.conjStarAlgAut_apply] using hspec

      calc
        star (UA : CMatrix a) * rhoAB.marginalA.matrix * (UA : CMatrix a)
            = star (UA : CMatrix a) *
                ((UA : CMatrix a) *
                  Matrix.diagonal
                    (fun k : a =>
                      (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ)) *
                  star (UA : CMatrix a)) *
                (UA : CMatrix a) := by
                  rw [hρA]
        _ = (star (UA : CMatrix a) * (UA : CMatrix a)) *
              Matrix.diagonal
                (fun k : a =>
                  (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ)) *
              (star (UA : CMatrix a) * (UA : CMatrix a)) := by
                noncomm_ring
        _ = Matrix.diagonal
              (fun k : a =>
                (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ)) := by
              rw [Unitary.coe_star_mul_self]
              simp
    have hentry :
        (partialTraceB (a := a) (b := b) M) i i =
          (Matrix.diagonal
            (fun k : a => (((stateSpectralWeight rhoAB.marginalA k : NNReal) : ℝ) : ℂ))
              : CMatrix a) i i := by
      rw [hptM, hdiag]
    have hre := congrArg Complex.re hentry
    simpa [partialTraceB, Matrix.diagonal, M] using hre
  calc
    ∑ x : Prod a b, ∑ j : b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ)
        =
      ∑ j : b, ∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ) := by
        rw [Finset.sum_comm]
    _ = ∑ j : b, (M (i, j) (i, j)).re := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        exact productMarginalNussbaumSzkolaOverlap_weighted_col_sum_eq_productBasis_diag
          rhoAB (i, j)
    _ = ((stateSpectralWeight rhoAB.marginalA i : NNReal) : ℝ) := hdiag_sum

/-- The second marginal of the product-marginal Nussbaum--Szkola `p`
distribution is the spectral distribution of `rhoAB.marginalB`. -/
theorem productMarginalNussbaumSzkolaOverlap_weighted_snd_sum
    (rhoAB : State (Prod a b)) (j : b) :
    ∑ x : Prod a b, ∑ i : a,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ) =
      ((stateSpectralWeight rhoAB.marginalB j : NNReal) : ℝ) := by
  classical
  let UA : Matrix.unitaryGroup a ℂ :=
    rhoAB.marginalA.pos.isHermitian.eigenvectorUnitary
  let UB : Matrix.unitaryGroup b ℂ :=
    rhoAB.marginalB.pos.isHermitian.eigenvectorUnitary
  let Uprod : Matrix.unitaryGroup (Prod a b) ℂ :=
    productMarginalEigenvectorUnitary rhoAB
  let M : CMatrix (Prod a b) :=
    star (Uprod : CMatrix (Prod a b)) * rhoAB.matrix * (Uprod : CMatrix (Prod a b))
  have hdiag_sum :
      ∑ i : a, (M (i, j) (i, j)).re =
        ((stateSpectralWeight rhoAB.marginalB j : NNReal) : ℝ) := by
    have hpt :=
      partialTraceA_local_unitary_conj (a := a) (b := b)
        rhoAB.matrix UA UB
    have hUprod :
        (Uprod : CMatrix (Prod a b)) =
          Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b) := by
      rfl
    have hptM :
        partialTraceA (a := a) (b := b) M =
          star (UB : CMatrix b) * rhoAB.marginalB.matrix * (UB : CMatrix b) := by
      simpa [M, Uprod, hUprod, State.marginalB_matrix] using hpt
    have hdiag :
        star (UB : CMatrix b) * rhoAB.marginalB.matrix * (UB : CMatrix b) =
          Matrix.diagonal
            (fun k : b => (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ)) := by
      have hspec := rhoAB.marginalB.pos.isHermitian.spectral_theorem
      have hρB :
          rhoAB.marginalB.matrix =
            (UB : CMatrix b) *
              Matrix.diagonal
                (fun k : b =>
                  (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ)) *
              star (UB : CMatrix b) := by
        rw [show (RCLike.ofReal ∘ rhoAB.marginalB.pos.isHermitian.eigenvalues) =
              (fun i => ((rhoAB.marginalB.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl]
          at hspec
        show rhoAB.marginalB.matrix =
          (UB : CMatrix b) *
            (Matrix.diagonal fun k : b =>
              ((rhoAB.marginalB.pos.isHermitian.eigenvalues k : ℝ) : ℂ)) *
            star (UB : CMatrix b)
        simpa [UB, Unitary.conjStarAlgAut_apply] using hspec

      calc
        star (UB : CMatrix b) * rhoAB.marginalB.matrix * (UB : CMatrix b)
            = star (UB : CMatrix b) *
                ((UB : CMatrix b) *
                  Matrix.diagonal
                    (fun k : b =>
                      (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ)) *
                  star (UB : CMatrix b)) *
                (UB : CMatrix b) := by
                  rw [hρB]
        _ = (star (UB : CMatrix b) * (UB : CMatrix b)) *
              Matrix.diagonal
                (fun k : b =>
                  (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ)) *
              (star (UB : CMatrix b) * (UB : CMatrix b)) := by
                noncomm_ring
        _ = Matrix.diagonal
              (fun k : b =>
                (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ)) := by
              rw [Unitary.coe_star_mul_self]
              simp
    have hentry :
        (partialTraceA (a := a) (b := b) M) j j =
          (Matrix.diagonal
            (fun k : b => (((stateSpectralWeight rhoAB.marginalB k : NNReal) : ℝ) : ℂ))
              : CMatrix b) j j := by
      rw [hptM, hdiag]
    have hre := congrArg Complex.re hentry
    simpa [partialTraceA, Matrix.diagonal, M] using hre
  calc
    ∑ x : Prod a b, ∑ i : a,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ)
        =
      ∑ i : a, ∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x (i, j) : NNReal) : ℝ) := by
        rw [Finset.sum_comm]
    _ = ∑ i : a, (M (i, j) (i, j)).re := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        exact productMarginalNussbaumSzkolaOverlap_weighted_col_sum_eq_productBasis_diag
          rhoAB (i, j)
    _ = ((stateSpectralWeight rhoAB.marginalB j : NNReal) : ℝ) := hdiag_sum

/-- The log of the product-marginal spectral weight splits after multiplying by
the joint diagonal weight.  If one marginal eigenvalue is zero, the support
bridge makes the joint diagonal weight zero as well. -/
theorem productMarginalNussbaumSzkolaModel_weighted_log_product
    (rhoAB : State (Prod a b)) (y : Prod a b) :
    (∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ)) *
        Real.log ((productMarginalSpectralWeight rhoAB y : NNReal) : ℝ) =
      (∑ x : Prod a b,
        ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
          ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ)) *
        (Real.log ((stateSpectralWeight rhoAB.marginalA y.1 : NNReal) : ℝ) +
          Real.log ((stateSpectralWeight rhoAB.marginalB y.2 : NNReal) : ℝ)) := by
  classical
  by_cases hmu : productMarginalSpectralWeight rhoAB y = 0
  · have hcoeff_zero :
        ∑ x : Prod a b,
          ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
            ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro x _hx
      have hq :
          (productMarginalNussbaumSzkolaModel rhoAB).q (x, y) = 0 := by
        simp [productMarginalNussbaumSzkolaModel, hmu]
      have hp :
          (productMarginalNussbaumSzkolaModel rhoAB).p (x, y) = 0 := by
        by_contra hp_ne
        exact (productMarginalNussbaumSzkolaModel_p_supportedBy_q rhoAB (x, y) hp_ne) hq
      have hfactor :
          ((stateSpectralWeight rhoAB x : NNReal) : ℝ) *
            ((productMarginalNussbaumSzkolaOverlap rhoAB x y : NNReal) : ℝ) = 0 := by
        have hpR : (((productMarginalNussbaumSzkolaModel rhoAB).p (x, y) : NNReal) : ℝ) = 0 := by
          rw [hp]
          norm_num
        simpa [productMarginalNussbaumSzkolaModel, NNReal.coe_mul] using hpR
      exact hfactor
    simp [hcoeff_zero]
  · have hA_ne : stateSpectralWeight rhoAB.marginalA y.1 ≠ 0 :=
      (mul_ne_zero_iff.mp (by simpa [productMarginalSpectralWeight] using hmu)).1
    have hB_ne : stateSpectralWeight rhoAB.marginalB y.2 ≠ 0 :=
      (mul_ne_zero_iff.mp (by simpa [productMarginalSpectralWeight] using hmu)).2
    have hA_pos : 0 < ((stateSpectralWeight rhoAB.marginalA y.1 : NNReal) : ℝ) := by
      have hnn : (0 : NNReal) < stateSpectralWeight rhoAB.marginalA y.1 :=
        lt_of_le_of_ne (show (0 : NNReal) ≤ stateSpectralWeight rhoAB.marginalA y.1 from zero_le)
          (Ne.symm hA_ne)
      exact_mod_cast hnn
    have hB_pos : 0 < ((stateSpectralWeight rhoAB.marginalB y.2 : NNReal) : ℝ) := by
      have hnn : (0 : NNReal) < stateSpectralWeight rhoAB.marginalB y.2 :=
        lt_of_le_of_ne (show (0 : NNReal) ≤ stateSpectralWeight rhoAB.marginalB y.2 from zero_le)
          (Ne.symm hB_ne)
      exact_mod_cast hnn
    rw [productMarginalSpectralWeight, NNReal.coe_mul]
    rw [Real.log_mul hA_pos.ne' hB_pos.ne']

end BinaryHypothesisTest

namespace State

/-- Entropy as the spectral-weight sum used by the Nussbaum--Szkola models. -/
theorem vonNeumann_eq_neg_sum_stateSpectralWeight (ρ : State a) :
    ρ.vonNeumann =
      -∑ x : a, xlog2 ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) := by
  unfold State.vonNeumann BinaryHypothesisTest.stateSpectralWeight
  congr 1

/-- Change-of-base bridge for the entropy summand used in spectral sums. -/
private lemma xlog2_mul_log_two {x : ℝ} (hx : 0 ≤ x) :
    xlog2 x * Real.log 2 = x * Real.log x := by
  by_cases hzx : x = 0
  · simp [xlog2, hzx, Real.log_zero]
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzx)
    simp only [xlog2, if_neg (ne_of_gt hxp), log2]
    field_simp

/-- Spectral log sums are the negative von Neumann entropy after dividing by
`log 2`. -/
theorem spectralWeight_mul_log_div_log_two_eq_neg_vonNeumann
    (ρ : State a) :
    (∑ x : a,
        ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) *
          Real.log ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ)) /
      Real.log 2 =
        -ρ.vonNeumann := by
  classical
  have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have hmul :
      (∑ x : a,
          xlog2 ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ)) *
        Real.log 2 =
      ∑ x : a,
        ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) *
          Real.log ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro x _hx
    exact xlog2_mul_log_two (NNReal.coe_nonneg _)
  have hdiv :
      (∑ x : a,
          ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) *
            Real.log ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ)) /
        Real.log 2 =
      ∑ x : a,
        xlog2 ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) := by
    calc
      ((∑ x : a,
          ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) *
            Real.log ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ)) /
          Real.log 2) =
        ((∑ x : a,
          xlog2 ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ)) *
          Real.log 2) / Real.log 2 := by
          rw [hmul]
      _ = ∑ x : a,
          xlog2 ((BinaryHypothesisTest.stateSpectralWeight ρ x : NNReal) : ℝ) := by
          field_simp [hlog_ne]
  rw [hdiv, vonNeumann_eq_neg_sum_stateSpectralWeight]
  ring

end State

end

end QIT
end

/- QIT.Information.Entropy.RelativeEntropyTraceLog -/
section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QIT

universe u

noncomputable section

namespace Matrix

end Matrix

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- Finite trace-log branch of PSD-reference quantum relative entropy.

The branch is written on the positive spectral support of the PSD reference.
The compressed reference is positive definite there, so `psdLog` is the usual
functional-calculus logarithm on the source-supported domain. -/
noncomputable def relativeEntropyPSDReferenceTraceLogFinite
    (rho : State a) (sigma : CMatrix a) (hSigma : sigma.PosSemidef)
    (hSupport : Matrix.Supports rho.matrix sigma) : Real := by
  classical
  let rhoC : State (psdSupportIndex sigma hSigma) :=
    psdSupportCompressedState rho hSigma hSupport
  let sigmaC : CMatrix (psdSupportIndex sigma hSigma) :=
    psdSupportCompress sigma hSigma sigma
  have hSigmaC : sigmaC.PosDef := by
    simpa [sigmaC] using psdSupportCompressedState_reference_posDef hSigma
  exact
    -rhoC.vonNeumann -
      ((rhoC.matrix * psdLog sigmaC hSigmaC).trace.re / Real.log 2)

/-- Source-facing extended-real trace-log PSD-reference relative entropy.

This is the Khatri--Wilde/Tomamichel support convention: the trace-log finite
branch is used when `rho` is supported by `sigma`; otherwise the value is
`+infty`. -/
noncomputable def relativeEntropyPSDReferenceTraceLogE
    (rho : State a) (sigma : CMatrix a) (hSigma : sigma.PosSemidef) : EReal := by
  classical
  exact
    if hSupport : Matrix.Supports rho.matrix sigma then
      (relativeEntropyPSDReferenceTraceLogFinite rho sigma hSigma hSupport : EReal)
    else
      (⊤ : EReal)

/-- Canonical state-state quantum relative entropy as an extended real, using
the trace-log support convention. -/
noncomputable def relativeEntropy (rho sigma : State a) : EReal :=
  relativeEntropyPSDReferenceTraceLogE rho sigma.matrix sigma.pos

@[simp]
theorem relativeEntropyPSDReferenceTraceLogE_eq_top_of_not_supports
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (hSupport : ¬ Matrix.Supports rho.matrix sigma) :
    relativeEntropyPSDReferenceTraceLogE rho sigma hSigma = (⊤ : EReal) := by
  simp [relativeEntropyPSDReferenceTraceLogE, hSupport]

@[simp]
theorem relativeEntropyPSDReferenceTraceLogE_eq_coe_of_supports
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (hSupport : Matrix.Supports rho.matrix sigma) :
    relativeEntropyPSDReferenceTraceLogE rho sigma hSigma =
      (relativeEntropyPSDReferenceTraceLogFinite rho sigma hSigma hSupport : EReal) := by
  simp [relativeEntropyPSDReferenceTraceLogE, hSupport]

end State

variable {a : Type u} [Fintype a] [DecidableEq a]

end

end QIT
end

/- QIT.Information.Renyi.RenyiDPI.Domain -/
section
open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

section ComplexInterpolation

/-- Constant-bound form of the Hadamard three-lines theorem.

This is the version used after normalizing a trace-pairing analytic family by
the candidate Schatten bound. The constant is assumed positive; zero-norm test
operators are handled separately by the surrounding Schatten variational
interface. -/
theorem complex_three_lines_const_bound
    {f : ℂ → ℂ} {θ C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 < C)
    (hd : DiffContOnCl ℂ f (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ f) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hleft : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖f z‖ ≤ C)
    (hright : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ), ‖f z‖ ≤ C) :
    ‖f (θ : ℂ)‖ ≤ C := by
  have hz : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ0, hθ1]
  have h :=
    Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      (f := f) (z := (θ : ℂ)) (a := C) (b := C)
      (l := (0 : ℝ)) (u := (1 : ℝ))
      (by norm_num) hz hd hB hleft hright
  have hmain : ‖f (θ : ℂ)‖ ≤ C ^ (1 - θ) * C ^ θ := by
    simpa using h
  have hrhs : C ^ (1 - θ) * C ^ θ = C := by
    calc
      C ^ (1 - θ) * C ^ θ = C ^ ((1 - θ) + θ) := by
        rw [← Real.rpow_add hC]
      _ = C ^ (1 : ℝ) := by ring_nf
      _ = C := by rw [Real.rpow_one]
  exact hmain.trans_eq hrhs

/-- Constant-bound three-lines theorem for the local Beigi strip convention.

This is the non-normalized companion to
`complex_three_lines_unit_bound_neg_half_strip`, used after scaling the scalar
trace-pairing family by its candidate Schatten bound. -/
theorem complex_three_lines_const_bound_neg_half_strip
    {f : ℂ → ℂ} {θ C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 < C)
    (hd : DiffContOnCl ℂ (fun w : ℂ => f (-(w / 2)))
      (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ (fun w : ℂ => f (-(w / 2)))) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hleft : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖f z‖ ≤ C)
    (hright : ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ), ‖f z‖ ≤ C) :
    ‖f (-((θ : ℂ) / 2))‖ ≤ C := by
  have hleft' : ∀ w ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖f (-(w / 2))‖ ≤ C := by
    intro w hw
    apply hleft
    simpa [Complex.div_re, hw]
  have hright' : ∀ w ∈ Complex.re ⁻¹' ({1} : Set ℝ), ‖f (-(w / 2))‖ ≤ C := by
    intro w hw
    apply hright
    simp at hw
    norm_num [Complex.div_re, hw]
  have h := complex_three_lines_const_bound (f := fun w : ℂ => f (-(w / 2)))
    hθ0 hθ1 hC hd hB hleft' hright'
  simpa using h

/-- For Holder-conjugate exponents, the interpolation parameter `θ = 1 / q`
lies in the unit interval. -/
theorem holderConjugate_inv_right_mem_unit_interval
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    0 ≤ 1 / q ∧ 1 / q ≤ 1 := by
  constructor
  · exact one_div_nonneg.mpr (le_of_lt hpq.symm.pos)
  · rw [one_div]
    exact inv_le_one_of_one_le₀ (le_of_lt hpq.symm.lt)

end ComplexInterpolation

namespace MatrixMap

section L2OperatorEndpoint

open scoped Matrix.Norms.L2Operator

local instance cMatrixNonUnitalCStarAlgebraForEndpoint (n : Type*) [Fintype n]
    [DecidableEq n] : NonUnitalCStarAlgebra (Matrix n n ℂ) := ⟨⟩

local instance cMatrixCStarAlgebraForEndpoint (n : Type*) [Fintype n]
    [DecidableEq n] : CStarAlgebra (Matrix n n ℂ) := ⟨⟩

/-- The L2-operator norm of the finite matrix identity is at most one.

The nonempty case has equality, but the inequality is the endpoint fact that is
valid without adding a `Nonempty` assumption on the finite index type. -/
theorem cMatrix_l2OperatorNorm_one_le :
    ‖(1 : CMatrix a)‖ ≤ (1 : ℝ) := by
  rw [Matrix.cstar_norm_def]
  simpa [ContinuousLinearMap.one_def] using
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := EuclideanSpace ℂ a))

/-- Matrix unit-ball criterion for the L2 operator norm.

This is the finite-dimensional C⋆-algebra step behind the `p = ∞` endpoint:
`Xᴴ X ≤ I` implies `‖X‖∞ ≤ 1`. -/
theorem cMatrix_l2OperatorNorm_le_one_of_conjTranspose_mul_self_le_one
    (X : CMatrix a) (hX : Matrix.conjTranspose X * X ≤ 1) :
    ‖X‖ ≤ (1 : ℝ) := by
  have hpos : 0 ≤ Matrix.conjTranspose X * X := by
    exact Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.posSemidef_conjTranspose_mul_self X)
  have hnorm_sq_le_norm_one :
      ‖Matrix.conjTranspose X * X‖ ≤ ‖(1 : CMatrix a)‖ :=
    CStarAlgebra.norm_le_norm_of_nonneg_of_le hpos hX
  have hnorm_one_le : ‖(1 : CMatrix a)‖ ≤ (1 : ℝ) :=
    cMatrix_l2OperatorNorm_one_le
  have hnorm_sq_le_one : ‖Matrix.conjTranspose X * X‖ ≤ (1 : ℝ) :=
    hnorm_sq_le_norm_one.trans hnorm_one_le
  have hnorm_eq :
      ‖Matrix.conjTranspose X * X‖ = ‖X‖ * ‖X‖ := by
    simpa [Matrix.star_eq_conjTranspose] using
      (CStarRing.norm_star_mul_self (x := X))
  have hmul : ‖X‖ * ‖X‖ ≤ (1 : ℝ) := by
    rwa [hnorm_eq] at hnorm_sq_le_one
  have hsq : ‖X‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    simpa [pow_two] using hmul
  exact (sq_le_sq₀ (norm_nonneg X) zero_le_one).1 hsq

/-- Converse unit-ball criterion for the finite-dimensional L2 operator norm:
`‖X‖∞ ≤ 1` implies `Xᴴ X ≤ I`.

This lets Beigi endpoint contractions proved as operator-norm estimates feed
the trace-norm variational API, which represents test contractions by the
matrix-order condition `XᴴX ≤ I`. -/
theorem cMatrix_conjTranspose_mul_self_le_one_of_l2OperatorNorm_le_one
    (X : CMatrix a) (hX : ‖X‖ ≤ (1 : ℝ)) :
    Matrix.conjTranspose X * X ≤ 1 := by
  have hpos : 0 ≤ Matrix.conjTranspose X * X := by
    exact Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.posSemidef_conjTranspose_mul_self X)
  have hnorm_eq :
      ‖Matrix.conjTranspose X * X‖ = ‖X‖ * ‖X‖ := by
    simpa [Matrix.star_eq_conjTranspose] using
      (CStarRing.norm_star_mul_self (x := X))
  have hnorm_le : ‖Matrix.conjTranspose X * X‖ ≤ (1 : ℝ) := by
    rw [hnorm_eq]
    have hmul : ‖X‖ * ‖X‖ ≤ (1 : ℝ) * (1 : ℝ) :=
      mul_le_mul hX hX (norm_nonneg X) zero_le_one
    simpa using hmul
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg
    (Matrix.conjTranspose X * X) hpos).mp hnorm_le

/-- Turning a Schrödinger-picture Kraus family into a Heisenberg adjoint of the
conjugate-transpose family recovers the original Kraus map. -/
theorem krausAdjoint_conjTranspose_family_eq_ofKraus
    {κ : Type*} [Fintype κ]
    (K : κ → Matrix b a ℂ) (X : CMatrix a) :
    MatrixMap.krausAdjoint (fun k => Matrix.conjTranspose (K k)) X =
      MatrixMap.ofKraus K X := by
  unfold MatrixMap.krausAdjoint MatrixMap.ofKraus
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.conjTranspose_conjTranspose]

/-- Kadison-Schwarz inequality for a unital Kraus map in Schrödinger picture.

It is obtained by applying the existing Heisenberg-adjoint Kadison-Schwarz
lemma to the conjugate-transpose Kraus family. -/
theorem ofKraus_conjTranspose_mul_self_le_of_unital
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hUnital : MatrixMap.ofKraus K (1 : CMatrix a) = (1 : CMatrix b))
    (X : CMatrix a) :
    Matrix.conjTranspose (MatrixMap.ofKraus K X) * MatrixMap.ofKraus K X ≤
      MatrixMap.ofKraus K (Matrix.conjTranspose X * X) := by
  let L : κ → Matrix a b ℂ := fun k => Matrix.conjTranspose (K k)
  have hLone : MatrixMap.krausAdjoint L (1 : CMatrix a) = (1 : CMatrix b) := by
    simpa [L, krausAdjoint_conjTranspose_family_eq_ofKraus] using hUnital
  have hKS :=
    MatrixMap.krausAdjoint_conjTranspose_mul_self_le_of_krausAdjoint_one
      L hLone X
  simpa [L, krausAdjoint_conjTranspose_family_eq_ofKraus] using hKS

/-- Unit-ball operator-norm contraction for unital finite Kraus maps.

This is the source-specific `p = ∞` endpoint needed by the Beigi interpolation
route: a unital CP Kraus map sends contractions to contractions. -/
theorem opNorm_contract_ofKraus_of_unital_on_unitBall
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hUnital : MatrixMap.ofKraus K (1 : CMatrix a) = (1 : CMatrix b))
    {X : CMatrix a} (hX : Matrix.conjTranspose X * X ≤ 1) :
    ‖MatrixMap.ofKraus K X‖ ≤ (1 : ℝ) := by
  have hKS := ofKraus_conjTranspose_mul_self_le_of_unital K hUnital X
  have hsub_pos : (1 - Matrix.conjTranspose X * X).PosSemidef := by
    simpa [Matrix.le_iff] using hX
  have hmap_sub_pos :
      (MatrixMap.ofKraus K (1 - Matrix.conjTranspose X * X)).PosSemidef :=
    MatrixMap.ofKraus_mapsPositive K (1 - Matrix.conjTranspose X * X) hsub_pos
  have hmap_le_one :
      MatrixMap.ofKraus K (Matrix.conjTranspose X * X) ≤ (1 : CMatrix b) := by
    rw [Matrix.le_iff]
    simpa [map_sub, hUnital] using hmap_sub_pos
  have hY_le_one :
      Matrix.conjTranspose (MatrixMap.ofKraus K X) * MatrixMap.ofKraus K X ≤
        (1 : CMatrix b) :=
    hKS.trans hmap_le_one
  exact cMatrix_l2OperatorNorm_le_one_of_conjTranspose_mul_self_le_one
    (MatrixMap.ofKraus K X) hY_le_one

end L2OperatorEndpoint

/-- Right multiplication by a finite-dimensional contraction does not increase
the trace norm.

This is a local helper for the Beigi endpoint estimates: the boundary complex
powers are used only through the contraction condition `KᴴK ≤ I`. -/
theorem traceNorm_mul_contraction_le
    (M K : CMatrix a) (hK : Matrix.conjTranspose K * K ≤ 1) :
    traceNorm (M * K) ≤ traceNorm M := by
  classical
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace (M * K)
  rw [← hU]
  let KU : CMatrix a := K * (U : CMatrix a)
  have hKU : Matrix.conjTranspose KU * KU ≤ 1 := by
    have hdiff : (1 - Matrix.conjTranspose K * K).PosSemidef := by
      simpa [Matrix.le_iff] using hK
    have hconj :
        (star (U : CMatrix a) * (1 - Matrix.conjTranspose K * K) *
          (U : CMatrix a)).PosSemidef := by
      exact hdiff.conjTranspose_mul_mul_same (U : CMatrix a)
    have hUstarU :
        Matrix.conjTranspose (U : CMatrix a) * (U : CMatrix a) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Unitary.coe_star_mul_self U : star (U : CMatrix a) * (U : CMatrix a) = 1)
    have heq :
        1 - Matrix.conjTranspose KU * KU =
          star (U : CMatrix a) * (1 - Matrix.conjTranspose K * K) *
            (U : CMatrix a) := by
      calc
        1 - Matrix.conjTranspose KU * KU =
            Matrix.conjTranspose (U : CMatrix a) * (U : CMatrix a) -
              Matrix.conjTranspose KU * KU := by rw [hUstarU]
        _ = star (U : CMatrix a) * (1 - Matrix.conjTranspose K * K) *
            (U : CMatrix a) := by
              simp [KU, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
              noncomm_ring
    rw [Matrix.le_iff]
    rwa [heq]
  have htrace : ((M * K) * (U : CMatrix a)).trace = (M * KU).trace := by
    simp [KU, Matrix.mul_assoc]
  rw [htrace]
  exact traceNorm_variational_contraction_abs_trace_le M KU hKU

/-- Left multiplication by a square isometry does not increase the trace norm.

This companion to `traceNorm_mul_contraction_le` is the exact form needed for
the Beigi boundary reference factors. -/
theorem traceNorm_isometry_mul_le
    (K M : CMatrix a) (hK : Matrix.conjTranspose K * K = 1) :
    traceNorm (K * M) ≤ traceNorm M := by
  classical
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace (K * M)
  rw [← hU]
  let UK : CMatrix a := (U : CMatrix a) * K
  have hUK : Matrix.conjTranspose UK * UK ≤ 1 := by
    have hUstarU :
        Matrix.conjTranspose (U : CMatrix a) * (U : CMatrix a) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Unitary.coe_star_mul_self U : star (U : CMatrix a) * (U : CMatrix a) = 1)
    have hUKeq : Matrix.conjTranspose UK * UK = 1 := by
      calc
        Matrix.conjTranspose UK * UK =
            Matrix.conjTranspose K *
              (Matrix.conjTranspose (U : CMatrix a) * (U : CMatrix a)) * K := by
              simp [UK, Matrix.mul_assoc]
        _ = Matrix.conjTranspose K * K := by rw [hUstarU]; simp
        _ = 1 := hK
    rw [hUKeq]
  have htrace : ((K * M) * (U : CMatrix a)).trace = (M * UK).trace := by
    calc
      ((K * M) * (U : CMatrix a)).trace =
          ((U : CMatrix a) * (K * M)).trace := by rw [Matrix.trace_mul_comm]
      _ = (((U : CMatrix a) * K) * M).trace := by simp [Matrix.mul_assoc]
      _ = (M * UK).trace := by
            rw [Matrix.trace_mul_comm]
  rw [htrace]
  exact traceNorm_variational_contraction_abs_trace_le M UK hUK

/-- The product of two finite-dimensional contractions is a contraction. -/
theorem cMatrix_contraction_mul
    (A B : CMatrix a)
    (hA : Matrix.conjTranspose A * A ≤ 1)
    (hB : Matrix.conjTranspose B * B ≤ 1) :
    Matrix.conjTranspose (A * B) * (A * B) ≤ 1 := by
  have hdiffA : (1 - Matrix.conjTranspose A * A).PosSemidef := by
    simpa [Matrix.le_iff] using hA
  have hconj :
      (Matrix.conjTranspose B * (1 - Matrix.conjTranspose A * A) * B).PosSemidef := by
    simpa [Matrix.star_eq_conjTranspose] using
      hdiffA.conjTranspose_mul_mul_same B
  have hle : Matrix.conjTranspose (A * B) * (A * B) ≤
      Matrix.conjTranspose B * B := by
    rw [Matrix.le_iff]
    convert! hconj using 1
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    noncomm_ring
  exact hle.trans hB

/-- Two-sided multiplication by left isometry and right contraction does not
increase the trace norm. -/
theorem traceNorm_isometry_mul_contraction_mul_le
    (L M R : CMatrix a)
    (hL : Matrix.conjTranspose L * L = 1)
    (hR : Matrix.conjTranspose R * R ≤ 1) :
    traceNorm (L * M * R) ≤ traceNorm M := by
  exact (traceNorm_mul_contraction_le (L * M) R hR).trans
    (traceNorm_isometry_mul_le L M hL)

/-- Complex scalar multiplication is bounded by the scalar norm in trace norm. -/
theorem traceNorm_complex_smul_le (c : ℂ) (M : CMatrix a) :
    traceNorm (c • M) ≤ ‖c‖ * traceNorm M := by
  classical
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace (c • M)
  rw [← hU]
  have htrace :
      (((c • M) * (U : CMatrix a)).trace) =
        c * ((M * (U : CMatrix a)).trace) := by
    simp [Matrix.trace_smul]
  have habs :
      Complex.abs (c * ((M * (U : CMatrix a)).trace)) =
        ‖c‖ * Complex.abs ((M * (U : CMatrix a)).trace) := by
    simp [Complex.abs]
  calc
    Complex.abs (((c • M) * (U : CMatrix a)).trace) =
        ‖c‖ * Complex.abs ((M * (U : CMatrix a)).trace) := by
          rw [htrace, habs]
    _ ≤ ‖c‖ * traceNorm M :=
        mul_le_mul_of_nonneg_left
          (traceNorm_variational_unitary_abs_trace_le M U) (norm_nonneg c)

/-- Trace pairing with a contraction is bounded by the trace norm of the other
factor. -/
theorem abs_trace_mul_le_of_traceNorm_le_of_contraction
    (Y W : CMatrix a) {C : ℝ}
    (hY : traceNorm Y ≤ C)
    (hW : Matrix.conjTranspose W * W ≤ 1) :
    Complex.abs ((W * Y).trace) ≤ C := by
  have hcycle : (W * Y).trace = (Y * W).trace := by
    rw [Matrix.trace_mul_comm]
  calc
    Complex.abs ((W * Y).trace) = Complex.abs ((Y * W).trace) := by rw [hcycle]
    _ ≤ traceNorm Y := traceNorm_variational_contraction_abs_trace_le Y W hW
    _ ≤ C := hY

/-- If `W / C` is a contraction and `Y` is in the trace-norm unit ball, then
the trace pairing of `W` with `Y` is bounded by `C`. -/
theorem abs_trace_mul_le_of_traceNorm_le_one_of_scaled_contraction
    (Y W : CMatrix a) {C : ℝ} (hCpos : 0 < C)
    (hY : traceNorm Y ≤ 1)
    (hW : Matrix.conjTranspose (((C : ℂ)⁻¹) • W) *
        (((C : ℂ)⁻¹) • W) ≤ 1) :
    Complex.abs ((W * Y).trace) ≤ C := by
  let W' : CMatrix a := ((C : ℂ)⁻¹) • W
  have hW_eq : W = (C : ℂ) • W' := by
    ext i j
    have hCne : (C : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hCpos
    simp [W', Matrix.smul_apply, hCne]
  have hpair : Complex.abs ((W' * Y).trace) ≤ 1 :=
    abs_trace_mul_le_of_traceNorm_le_of_contraction Y W' hY (by simpa [W'] using hW)
  have htrace : (W * Y).trace = (C : ℂ) * (W' * Y).trace := by
    rw [hW_eq]
    simp [Matrix.trace_smul]
  have hnormC : ‖(C : ℂ)‖ = C := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hCpos)]
  calc
    Complex.abs ((W * Y).trace) =
        ‖(C : ℂ) * (W' * Y).trace‖ := by rw [htrace]
    _ = C * Complex.abs ((W' * Y).trace) := by
          rw [norm_mul, hnormC]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpair (le_of_lt hCpos)
    _ = C := by ring

/-- The trace norm of a positive-definite complex power depends only on the
real part of the exponent. -/
theorem traceNorm_cMatrixPosDefComplexPower_eq_psdTracePower_re
    {A : CMatrix a} (hA : A.PosDef) (z : ℂ) :
    traceNorm (cMatrixPosDefComplexPower A hA z) =
      psdTracePower A hA.posSemidef z.re := by
  have hsqrt :
      psdSqrt (CFC.rpow A (2 * z.re)) = CFC.rpow A z.re := by
    have hsq :
        CFC.rpow A z.re * CFC.rpow A z.re = CFC.rpow A (2 * z.re) := by
      calc
        CFC.rpow A z.re * CFC.rpow A z.re =
            CFC.rpow A (z.re + z.re) := by
              exact (CFC.rpow_add (a := A) (x := z.re) (y := z.re) hA.isUnit).symm
        _ = CFC.rpow A (2 * z.re) := by ring_nf
    have hpos : (CFC.rpow A z.re).PosSemidef :=
      cMatrix_rpow_posSemidef (A := A) (s := z.re) hA.posSemidef
    simpa [psdSqrt] using
      (CFC.sqrt_unique (a := CFC.rpow A (2 * z.re))
        (b := CFC.rpow A z.re) hsq hpos.nonneg)
  have hgram :
      Matrix.conjTranspose (cMatrixPosDefComplexPower A hA z) *
          cMatrixPosDefComplexPower A hA z =
        CFC.rpow A (2 * z.re) := by
    simpa [Matrix.star_eq_conjTranspose] using
      cMatrixPosDefComplexPower_star_mul_self hA z
  rw [traceNorm, hgram, hsqrt]
  rfl

/-- Trace-norm contraction for trace-preserving Kraus maps.

This is the finite-dimensional `p = 1` endpoint used in Beigi's weighted
Schatten interpolation route. The proof is by trace-norm variational duality:
an output unitary witness is pulled back through the Heisenberg adjoint, and
Kadison-Schwarz for unital Kraus adjoints makes the pulled-back witness a
contraction. -/
theorem traceNorm_contract_ofKraus_of_tracePreserving
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (X : CMatrix a) :
    traceNorm ((MatrixMap.ofKraus K) X) ≤ traceNorm X := by
  classical
  obtain ⟨U, hU⟩ :=
    traceNorm_variational_exists_unitary_abs_trace ((MatrixMap.ofKraus K) X)
  rw [← hU]
  have hdual := MatrixMap.ofKraus_trace_duality K X (U : CMatrix b)
  rw [hdual]
  refine traceNorm_variational_contraction_abs_trace_le X
    (MatrixMap.krausAdjoint K (U : CMatrix b)) ?_
  have hUstarU :
      Matrix.conjTranspose (U : CMatrix b) * (U : CMatrix b) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self U : star (U : CMatrix b) * (U : CMatrix b) = 1)
  have hKS :=
    MatrixMap.krausAdjoint_conjTranspose_mul_self_le_of_tracePreserving
      K hTP (U : CMatrix b)
  have hone : MatrixMap.krausAdjoint K (1 : CMatrix b) = (1 : CMatrix a) :=
    MatrixMap.krausAdjoint_one_of_tracePreserving K hTP
  simpa [hUstarU, hone] using hKS

end MatrixMap

section ClassicalPower

variable {ι : Type*} [Fintype ι]

end ClassicalPower

namespace Classical

end Classical

namespace State

omit [Fintype a] in
theorem cMatrix_real_smul_one_posDef_local {r : ℝ} (hr : 0 < r) :
    (r • (1 : CMatrix a)).PosDef := by
  rw [show r • (1 : CMatrix a) = Matrix.diagonal (fun _ : a => (r : ℂ)) by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]]
  rw [Matrix.posDef_diagonal_iff]
  intro i
  exact_mod_cast hr

omit [Fintype a] in
theorem cMatrix_le_add_pos_smul_one {A : CMatrix a}
    {ε : ℝ} (hε : 0 < ε) :
    A ≤ A + ε • (1 : CMatrix a) := by
  rw [Matrix.le_iff]
  have hpos : (ε • (1 : CMatrix a)).PosSemidef :=
    (cMatrix_real_smul_one_posDef_local (a := a) hε).posSemidef
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hpos

omit [Fintype a] in
theorem cMatrix_posSemidef_add_pos_smul_one_posDef {A : CMatrix a}
    (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (A + ε • (1 : CMatrix a)).PosDef :=
  Matrix.PosDef.posSemidef_add hA
    (cMatrix_real_smul_one_posDef_local (a := a) hε)

end State

end

end QIT
end

/- QIT.Information.Renyi.FrankLieb.ScalarOperator -/
section
open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

universe u v w

namespace Matrix

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

end

end Matrix

namespace QIT

noncomputable section

open MeasureTheory

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- For a positive definite matrix, real powers of the nonsingular inverse
are the negative real powers of the original matrix. -/
public theorem cMatrix_rpow_nonsing_inv_eq_rpow_neg
    {B : CMatrix a} (hB : B.PosDef) (p : ℝ) :
    CFC.rpow B⁻¹ p = CFC.rpow B (-p) := by
  obtain ⟨u, hu⟩ := hB.isUnit
  have hBnonneg : (0 : CMatrix a) ≤ B :=
    Matrix.nonneg_iff_posSemidef.mpr hB.posSemidef
  have hinv : B⁻¹ = (↑u⁻¹ : CMatrix a) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu]
    simp
  calc
    CFC.rpow B⁻¹ p = CFC.rpow (↑u⁻¹ : CMatrix a) p := by
      rw [hinv]
    _ = CFC.rpow (↑u : CMatrix a) (-p) := by
      exact (CFC.rpow_neg u p (ha' := by simpa [hu] using hBnonneg)).symm
    _ = CFC.rpow B (-p) := by
      rw [hu]

end

end QIT
end


