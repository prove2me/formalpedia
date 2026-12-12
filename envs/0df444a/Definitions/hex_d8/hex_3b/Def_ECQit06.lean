-- Prove2me | Definitions.hex_d8.hex_3b.Def_ECQit06
-- name    : ECQit06
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:19:09.249688+00:00
-- url     : https://prove2.me/theorems/d83bc50b-466b-517f-9b92-0fbc3a8879e5
-- title:
--   Analytic functions for complex interpolation
-- statement:
--   The weighted channel map, its dual witness and their trace pairing extend to analytic functions on the interpolation strip. The values on the boundary satisfy the required trace-norm bounds.
-- source:
--   QuAIR Team, Lean-QIT, Apache 2.0. Selected proofs adapted to Lean 4.33.1. https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/RenyiDPI/HighAlpha.lean

import Definitions.hex_76.hex_cc.Def_ECQit05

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


/-- Output-side Holder dual effect for the sandwiched Renyi variational route:
`σ^((1-α)/(2α)) B σ^((1-α)/(2α))`. -/
def sandwichedRenyiHolderDualEffect (σ : State a) (B : CMatrix a) (α : ℝ) :
    CMatrix a :=
  let s := (1 - α) / (2 * α)
  let C := CFC.rpow σ.matrix s
  C * B * C

/-- The core trace-duality identity for the `α > 1` Holder route.

For a Kraus representation of the channel, pairing the output sandwiched inner
operator with a Holder unit-ball witness is exactly the input state paired with
the Kraus-adjoint pullback of the corresponding Holder dual effect. This is the
first nontrivial channel-specific step before proving the remaining q-unit-ball
contraction. -/
theorem sandwichedRenyi_inner_trace_eq_krausAdjoint_holderDualEffect
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (ρ σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (B : CMatrix b) (α : ℝ) :
    ((sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α * B).trace).re =
      (ρ.matrix *
        MatrixMap.krausAdjoint K
          (sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α)).trace.re := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix b := CFC.rpow (Φ.applyState σ).matrix s
  let X : CMatrix b := (Φ.applyState ρ).matrix
  have hcycle :
      ((sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α * B).trace) =
        (X * sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α).trace := by
    change (((C * X * C) * B).trace) = (X * (C * B * C)).trace
    calc
      ((C * X * C) * B).trace = ((C * X) * (C * B)).trace := by
        congr 1
        noncomm_ring
      _ = (((C * B) * C) * X).trace := by
        exact Matrix.trace_mul_cycle C X (C * B)
      _ = (X * (C * B * C)).trace := by
        rw [Matrix.trace_mul_comm]
  have hdual :
      (X * sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α).trace =
        (ρ.matrix *
          MatrixMap.krausAdjoint K
            (sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α)).trace := by
    change ((Φ.map ρ.matrix) *
        sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α).trace =
      (ρ.matrix *
        MatrixMap.krausAdjoint K
          (sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α)).trace
    rw [hK]
    exact MatrixMap.ofKraus_trace_duality K ρ.matrix
      (sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α)
  exact congrArg Complex.re (hcycle.trans hdual)

/-- Input-side Holder witness obtained by pulling an output witness back through
the Kraus adjoint and conjugating by the inverse sandwiched reference factor.

The q-unit-ball estimate for this witness is the remaining noncommutative
operator inequality in the α > 1 Holder route. -/
def sandwichedRenyiKrausAdjointInputWitness
    (σ : State a) (Φ : Channel a b) {κ : Type*} [Fintype κ]
    (K : κ → Matrix b a ℂ) (B : CMatrix b) (α : ℝ) : CMatrix a :=
  let s := (1 - α) / (2 * α)
  let D := CFC.rpow σ.matrix (-s)
  D * MatrixMap.krausAdjoint K
    (sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α) * D

/-- Rotated Kraus operators for the sandwiched Renyi Holder route.

For `s = (1 - α) / (2α)`, these are
`(Φσ)^s K σ^{-s}`. Their Heisenberg adjoint is exactly the input-side
Holder witness obtained by transporting an output witness through the channel.
-/
def sandwichedRenyiRotatedKraus
    (σ : State a) (τ : State b) {κ : Type*} [Fintype κ]
    (K : κ → Matrix b a ℂ) (α : ℝ) : κ → Matrix b a ℂ :=
  fun k =>
    let s := (1 - α) / (2 * α)
    CFC.rpow τ.matrix s * K k * CFC.rpow σ.matrix (-s)

/-- Complex-weighted rotated Kraus family for the interpolation proof route.

At a real exponent `s`, this is
`τ^s K σ^{-s}` and therefore specializes to the existing
`sandwichedRenyiRotatedKraus` when `s = (1 - α) / (2α)`. On imaginary boundary
lines the two reference factors are unitary by
`cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero`, providing the
matrix-power endpoint needed for the Riesz-Thorin step. -/
def sandwichedRenyiRotatedKrausComplex
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (z : ℂ) :
    κ → Matrix b a ℂ :=
  fun k =>
    cMatrixPosDefComplexPower τ.matrix hτ z * K k *
      cMatrixPosDefComplexPower σ.matrix hσ (-z)

/-- Real-axis specialization of the complex rotated Kraus family. -/
theorem sandwichedRenyiRotatedKrausComplex_ofReal
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (s : ℝ) :
    sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K (s : ℂ) =
      fun k => CFC.rpow τ.matrix s * K k * CFC.rpow σ.matrix (-s) := by
  funext k
  have hneg : -((s : ℂ)) = ((-s : ℝ) : ℂ) := by norm_num
  unfold sandwichedRenyiRotatedKrausComplex
  rw [cMatrixPosDefComplexPower_ofReal hτ s]
  rw [hneg, cMatrixPosDefComplexPower_ofReal hσ (-s)]

/-- Analytic weighted map for the Beigi interpolation route.

For a complex strip parameter `z`, this is the source-shaped map
`X ↦ τ^z Φ(σ^{-z} X σ^{-z}) τ^z`.  On the real axis it coincides with the
Kraus map generated by `τ^z K σ^{-z}`, while avoiding the anti-holomorphic
`conjTranspose` dependence that would appear in `MatrixMap.ofKraus` away from
the real axis. -/
def sandwichedRenyiWeightedMapComplex
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (z : ℂ) :
    MatrixMap a b where
  toFun X :=
    let T : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ z
    let S : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-z)
    T * MatrixMap.ofKraus K (S * X * S) * T
  map_add' X Y := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  map_smul' c X := by
    simp [Matrix.mul_assoc]

/-- On real interpolation parameters, the analytic weighted map agrees with
the corresponding rotated Kraus CP map. -/
theorem sandwichedRenyiWeightedMapComplex_ofReal_eq_ofKraus
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (s : ℝ)
    (X : CMatrix a) :
    sandwichedRenyiWeightedMapComplex σ hσ τ hτ K (s : ℂ) X =
      MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K (s : ℂ)) X := by
  let T : CMatrix b := CFC.rpow τ.matrix s
  let S : CMatrix a := CFC.rpow σ.matrix (-s)
  have hTstar : star T = T := by
    have hTpsd : T.PosSemidef := by
      simpa [T] using cMatrix_rpow_posSemidef (A := τ.matrix) (s := s) hτ.posSemidef
    exact hTpsd.isHermitian.eq
  have hSstar : star S = S := by
    have hSpsd : S.PosSemidef := by
      simpa [S] using cMatrix_rpow_posSemidef (A := σ.matrix) (s := -s) hσ.posSemidef
    exact hSpsd.isHermitian.eq
  have hneg : -((s : ℂ)) = ((-s : ℝ) : ℂ) := by norm_num
  have hconj :
      MatrixMap.ofKraus (fun k => T * K k * S) X =
        T * MatrixMap.ofKraus K (S * X * S) * T := by
    simpa [hSstar, hTstar, Matrix.mul_assoc] using
      (MatrixMap.ofKraus_conjugated_apply K T S X)
  have hfamily :
      (fun k => T * K k * S) =
        sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K (s : ℂ) := by
    funext k
    simp [T, S, sandwichedRenyiRotatedKrausComplex_ofReal]
  calc
    sandwichedRenyiWeightedMapComplex σ hσ τ hτ K (s : ℂ) X =
        T * MatrixMap.ofKraus K (S * X * S) * T := by
          change cMatrixPosDefComplexPower τ.matrix hτ (s : ℂ) *
              MatrixMap.ofKraus K
                (cMatrixPosDefComplexPower σ.matrix hσ (-((s : ℂ))) * X *
                  cMatrixPosDefComplexPower σ.matrix hσ (-((s : ℂ)))) *
                cMatrixPosDefComplexPower τ.matrix hτ (s : ℂ) =
              T * MatrixMap.ofKraus K (S * X * S) * T
          rw [cMatrixPosDefComplexPower_ofReal hτ s]
          rw [hneg, cMatrixPosDefComplexPower_ofReal hσ (-s)]
    _ = MatrixMap.ofKraus (fun k => T * K k * S) X := hconj.symm
    _ = MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K (s : ℂ)) X := by
          rw [hfamily]

/-- The source-shaped real rotated Kraus family is the real-axis point of the
complex interpolation family. -/
theorem sandwichedRenyiRotatedKraus_eq_complex_ofReal
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (α : ℝ) :
    sandwichedRenyiRotatedKraus σ τ K α =
      sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K
        (((1 - α) / (2 * α) : ℝ) : ℂ) := by
  funext k
  rw [sandwichedRenyiRotatedKrausComplex_ofReal]
  simp [sandwichedRenyiRotatedKraus]

/-- The real interpolation point `z = -1/(2q)` of the complex rotated family is
the source-shaped rotated Kraus map for Holder-conjugate `α` and `q`. -/
theorem sandwichedRenyiRotatedKraus_eq_complex_holderTheta
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (α q : ℝ) (hpq : α.HolderConjugate q) :
    sandwichedRenyiRotatedKraus σ τ K α =
      sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K (-(((1 / q : ℝ) : ℂ) / 2)) := by
  have hpoint : -((1 / q : ℝ) / 2) = (1 - α) / (2 * α) := by
    have htheta : 1 / q = 1 - 1 / α := by
      simpa [one_div] using hpq.one_sub_inv.symm
    have hα_ne : α ≠ 0 := ne_of_gt hpq.pos
    rw [htheta]
    field_simp [hα_ne]
    ring
  rw [sandwichedRenyiRotatedKraus_eq_complex_ofReal σ hσ τ hτ K α]
  congr 1
  exact_mod_cast hpoint.symm

/-- At the Holder interpolation point `z = -1/(2q)`, the analytic weighted map
is the source-shaped rotated Kraus map used in the sandwiched Renyi inner
operator. -/
theorem sandwichedRenyiWeightedMapComplex_holderTheta_eq_rotatedKraus
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (α q : ℝ) (hpq : α.HolderConjugate q) (X : CMatrix a) :
    sandwichedRenyiWeightedMapComplex σ hσ τ hτ K (-(((1 / q : ℝ) : ℂ) / 2)) X =
      MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) X := by
  have hpoint : (((-(1 / q) / 2 : ℝ) : ℂ)) = -(((1 / q : ℝ) : ℂ) / 2) := by
    norm_num [one_div, div_eq_mul_inv]
  rw [← hpoint, sandwichedRenyiWeightedMapComplex_ofReal_eq_ofKraus]
  rw [hpoint]
  rw [← sandwichedRenyiRotatedKraus_eq_complex_holderTheta σ hσ τ hτ K α q hpq]

/-- Scalar trace family built from the source-faithful analytic weighted map.

The paths `Apath` and `Bpath` are the Beigi/Riesz-Thorin input and dual
witness paths.  Keeping them explicit separates the algebraic weighted-map
alignment from the later choice of analytic Schatten-normalizing paths. -/
def sandwichedRenyiWeightedTraceFamily
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b) (z : ℂ) : ℂ :=
  ((sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z (Apath z)) * Bpath z).trace

/-- Left-boundary endpoint estimate for the source-faithful weighted trace
family, assuming the exact boundary norm facts for the path inputs.

This is the non-circular `p = 1` Beigi endpoint: trace-norm contraction comes
only from the original trace-preserving Kraus map, while the reference and dual
paths enter through finite-dimensional contraction conditions. -/
theorem sandwichedRenyiWeightedTraceFamily_left_bound_of_traceNorm
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    (C : ℝ) (z : ℂ)
    (hS : Matrix.conjTranspose (cMatrixPosDefComplexPower σ.matrix hσ (-z)) *
        cMatrixPosDefComplexPower σ.matrix hσ (-z) = 1)
    (hT : Matrix.conjTranspose (cMatrixPosDefComplexPower τ.matrix hτ z) *
        cMatrixPosDefComplexPower τ.matrix hτ z = 1)
    (hB : Matrix.conjTranspose (Bpath z) * Bpath z ≤ 1)
    (hA : traceNorm (Apath z) ≤ C) :
    ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z‖ ≤ C := by
  let T : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ z
  let S : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-z)
  let X : CMatrix a := Apath z
  let Y : CMatrix b := Bpath z
  let M : CMatrix b := MatrixMap.ofKraus K (S * X * S)
  have hS' : Matrix.conjTranspose S * S = 1 := by simpa [S] using hS
  have hT' : Matrix.conjTranspose T * T = 1 := by simpa [T] using hT
  have hTle : Matrix.conjTranspose T * T ≤ 1 := by rw [hT']
  have hY : Matrix.conjTranspose Y * Y ≤ 1 := by simpa [Y] using hB
  have hYT : Matrix.conjTranspose (Y * T) * (Y * T) ≤ 1 :=
    MatrixMap.cMatrix_contraction_mul Y T hY hTle
  have hW : Matrix.conjTranspose (T * Y * T) * (T * Y * T) ≤ 1 := by
    simpa [Matrix.mul_assoc] using
      MatrixMap.cMatrix_contraction_mul T (Y * T) hTle hYT
  have htrace :
      sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z =
        (M * (T * Y * T)).trace := by
    unfold sandwichedRenyiWeightedTraceFamily sandwichedRenyiWeightedMapComplex
    change ((T * MatrixMap.ofKraus K (S * X * S) * T) * Y).trace =
      (M * (T * Y * T)).trace
    calc
      ((T * MatrixMap.ofKraus K (S * X * S) * T) * Y).trace =
          (T * (M * T * Y)).trace := by simp [M, Matrix.mul_assoc]
      _ = ((M * T * Y) * T).trace := by rw [Matrix.trace_mul_comm]
      _ = (M * (T * Y * T)).trace := by simp [Matrix.mul_assoc]
  have hpair :
      ‖(M * (T * Y * T)).trace‖ ≤ traceNorm M := by
    simpa using traceNorm_variational_contraction_abs_trace_le M (T * Y * T) hW
  have hkraus : traceNorm M ≤ traceNorm (S * X * S) := by
    simpa [M] using MatrixMap.traceNorm_contract_ofKraus_of_tracePreserving
      K hTP (S * X * S)
  have hSX : traceNorm (S * X * S) ≤ traceNorm X :=
    MatrixMap.traceNorm_isometry_mul_contraction_mul_le S X S hS' (by rw [hS'])
  calc
    ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z‖ =
        ‖(M * (T * Y * T)).trace‖ := by rw [htrace]
    _ ≤ traceNorm M := hpair
    _ ≤ traceNorm (S * X * S) := hkraus
    _ ≤ traceNorm X := hSX
    _ ≤ C := by simpa [X] using hA

/-- The source-faithful weighted trace family hits the rotated-Kraus trace
pairing at the Holder interpolation point when the two analytic paths hit the
chosen input and dual witness there. -/
theorem sandwichedRenyiWeightedTraceFamily_holderTheta_target
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    (A : CMatrix a) (B : CMatrix b)
    (hAθ : Apath (-(((1 / q : ℝ) : ℂ) / 2)) = A)
    (hBθ : Bpath (-(((1 / q : ℝ) : ℂ) / 2)) = B) :
    sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath
        (-(((1 / q : ℝ) : ℂ) / 2)) =
      ((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace := by
  unfold sandwichedRenyiWeightedTraceFamily
  rw [hAθ, hBθ]
  rw [sandwichedRenyiWeightedMapComplex_holderTheta_eq_rotatedKraus
    σ hσ τ hτ K α q hpq A]

private theorem matrixPath_mul_differentiable
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {M : ℂ → Matrix m n ℂ} {N : ℂ → Matrix n p ℂ}
    (hM : Differentiable ℂ M) (hN : Differentiable ℂ N) :
    Differentiable ℂ fun z : ℂ => M z * N z := by
  change Differentiable ℂ fun z : ℂ => fun i j => (M z * N z) i j
  exact differentiable_pi.2 fun i =>
    differentiable_pi.2 fun j => by
      simp only [Matrix.mul_apply]
      change Differentiable ℂ fun z : ℂ => ∑ k, M z i k * N z k j
      have hsum : Differentiable ℂ
          (∑ k, fun z : ℂ => M z i k * N z k j) :=
        Differentiable.sum (u := Finset.univ)
        (A := fun k z => M z i k * N z k j)
        (fun k _ =>
          (differentiable_pi.mp (differentiable_pi.mp hM i) k).mul
            (differentiable_pi.mp (differentiable_pi.mp hN k) j))
      convert! hsum using 1
      ext z
      simp

private theorem matrixPath_smul_differentiable
    {m n : Type*} [Fintype m] [Fintype n]
    {c : ℂ → ℂ} {M : ℂ → Matrix m n ℂ}
    (hc : Differentiable ℂ c) (hM : Differentiable ℂ M) :
    Differentiable ℂ fun z : ℂ => c z • M z := by
  change Differentiable ℂ fun z : ℂ => fun i j => (c z • M z) i j
  exact differentiable_pi.2 fun i =>
    differentiable_pi.2 fun j => by
      change Differentiable ℂ fun z : ℂ => c z * M z i j
      exact hc.mul (differentiable_pi.mp (differentiable_pi.mp hM i) j)

private theorem matrixMap_ofKraus_path_differentiable
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    {Xpath : ℂ → CMatrix a} (hX : Differentiable ℂ Xpath) :
    Differentiable ℂ fun z : ℂ => MatrixMap.ofKraus K (Xpath z) := by
  change Differentiable ℂ fun z : ℂ => fun i j => (MatrixMap.ofKraus K (Xpath z)) i j
  apply differentiable_pi.2
  intro i
  apply differentiable_pi.2
  intro j
  unfold MatrixMap.ofKraus
  change Differentiable ℂ fun z : ℂ =>
    (∑ k, K k * Xpath z * Matrix.conjTranspose (K k)) i j
  simp only [Matrix.sum_apply]
  change Differentiable ℂ fun z : ℂ =>
    ∑ k, (K k * Xpath z * Matrix.conjTranspose (K k)) i j
  have hsum : Differentiable ℂ
      (∑ k, fun z : ℂ => (K k * Xpath z * Matrix.conjTranspose (K k)) i j) :=
    Differentiable.sum (u := Finset.univ)
    (A := fun k z => (K k * Xpath z * Matrix.conjTranspose (K k)) i j)
    (fun k _ => by
      have hterm : Differentiable ℂ fun z : ℂ =>
          K k * Xpath z * Matrix.conjTranspose (K k) :=
        matrixPath_mul_differentiable
          (matrixPath_mul_differentiable (differentiable_const (c := K k)) hX)
          (differentiable_const (c := Matrix.conjTranspose (K k)))
      exact differentiable_pi.mp (differentiable_pi.mp hterm i) j)
  convert! hsum using 1
  ext z
  simp

private theorem matrix_trace_path_differentiable
    {n : Type*} [Fintype n] {M : ℂ → CMatrix n}
    (hM : Differentiable ℂ M) :
    Differentiable ℂ fun z : ℂ => (M z).trace := by
  unfold Matrix.trace
  change Differentiable ℂ fun z : ℂ => ∑ i, M z i i
  have hsum : Differentiable ℂ (∑ i, fun z : ℂ => M z i i) :=
    Differentiable.sum (u := Finset.univ)
    (A := fun i z => M z i i)
    (fun i _ => differentiable_pi.mp (differentiable_pi.mp hM i) i)
  convert! hsum using 1
  ext z
  simp

/-- Holomorphicity of the source-faithful weighted trace family, assuming the
input and dual witness paths are holomorphic.

This is the analytic side of the Beigi/Riesz-Thorin spine after replacing the
non-holomorphic `ofKraus L_z` family by `sandwichedRenyiWeightedMapComplex`. -/
theorem sandwichedRenyiWeightedTraceFamily_differentiable
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    (hApath : Differentiable ℂ Apath) (hBpath : Differentiable ℂ Bpath) :
    Differentiable ℂ
      (sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath) := by
  let Tfun : ℂ → CMatrix b := fun z => cMatrixPosDefComplexPower τ.matrix hτ z
  let Sfun : ℂ → CMatrix a := fun z => cMatrixPosDefComplexPower σ.matrix hσ (-z)
  have hT : Differentiable ℂ Tfun := by
    simpa [Tfun] using cMatrixPosDefComplexPower_differentiable hτ
  have hS : Differentiable ℂ Sfun := by
    have hraw := cMatrixPosDefComplexPower_affine_differentiable hσ (-1 : ℂ) 0
    convert! hraw using 2
    ext z i
    simp [Sfun]
  have hinner : Differentiable ℂ fun z : ℂ => Sfun z * Apath z * Sfun z :=
    matrixPath_mul_differentiable (matrixPath_mul_differentiable hS hApath) hS
  have hkraus :
      Differentiable ℂ fun z : ℂ =>
        MatrixMap.ofKraus K (Sfun z * Apath z * Sfun z) :=
    matrixMap_ofKraus_path_differentiable K hinner
  have hweighted : Differentiable ℂ fun z : ℂ =>
      Tfun z * MatrixMap.ofKraus K (Sfun z * Apath z * Sfun z) * Tfun z :=
    matrixPath_mul_differentiable (matrixPath_mul_differentiable hT hkraus) hT
  have hpair : Differentiable ℂ fun z : ℂ =>
      (Tfun z * MatrixMap.ofKraus K (Sfun z * Apath z * Sfun z) * Tfun z) *
        Bpath z :=
    matrixPath_mul_differentiable hweighted hBpath
  have htrace : Differentiable ℂ fun z : ℂ =>
      ((Tfun z * MatrixMap.ofKraus K (Sfun z * Apath z * Sfun z) * Tfun z) *
        Bpath z).trace :=
    matrix_trace_path_differentiable hpair
  exact htrace

/-- The weighted trace family satisfies the `DiffContOnCl` analytic condition
required by the local Beigi three-lines handoff whenever its two matrix paths
are holomorphic. -/
theorem sandwichedRenyiWeightedTraceFamily_diffContOnCl_of_differentiable_paths
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    (hApath : Differentiable ℂ Apath) (hBpath : Differentiable ℂ Bpath) :
    DiffContOnCl ℂ
      (fun w : ℂ =>
        sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath (-(w / 2)))
      (Complex.HadamardThreeLines.verticalStrip 0 1) := by
  have hf :
      Differentiable ℂ
        (sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath) :=
    sandwichedRenyiWeightedTraceFamily_differentiable
      σ hσ τ hτ K Apath Bpath hApath hBpath
  have harg : Differentiable ℂ fun w : ℂ => -(w / 2) := by
    fun_prop
  exact (hf.comp harg).diffContOnCl

private theorem cMatrixPosDefComplexPower_one
    {A : CMatrix a} (hA : A.PosDef) :
    cMatrixPosDefComplexPower A hA (1 : ℂ) = A := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num]
  rw [cMatrixPosDefComplexPower_ofReal hA 1]
  exact CFC.rpow_one A (ha := Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)

/-- Beigi dual-witness path on the local strip: `B_z = B^(-2qz)`.

With the local convention `z = -w/2`, this is the standard path `B^(qw)`;
at the Holder interpolation point it is exactly `B`. -/
def sandwichedRenyiBeigiDualPath
    (B : CMatrix b) (hB : B.PosDef) (q : ℝ) (z : ℂ) : CMatrix b :=
  cMatrixPosDefComplexPower B hB (-(2 * (q : ℂ) * z))

theorem sandwichedRenyiBeigiDualPath_differentiable
    (B : CMatrix b) (hB : B.PosDef) (q : ℝ) :
    Differentiable ℂ (sandwichedRenyiBeigiDualPath B hB q) := by
  have key : Differentiable ℂ fun z : ℂ =>
      cMatrixPosDefComplexPower B hB ((-(2 * (q : ℂ))) * z + 0) :=
    cMatrixPosDefComplexPower_affine_differentiable hB (-(2 * (q : ℂ))) 0
  have hz : (fun z : ℂ => cMatrixPosDefComplexPower B hB ((-(2 * (q : ℂ))) * z + 0)) =
      sandwichedRenyiBeigiDualPath B hB q := by
    funext z
    simp only [sandwichedRenyiBeigiDualPath, neg_mul, add_zero]
  rw [hz] at key
  exact key

theorem sandwichedRenyiBeigiDualPath_holderTheta
    {B : CMatrix b} (hB : B.PosDef)
    {α q : ℝ} (hpq : α.HolderConjugate q) :
    sandwichedRenyiBeigiDualPath B hB q (-(((1 / q : ℝ) : ℂ) / 2)) = B := by
  have hq_ne : q ≠ 0 := ne_of_gt hpq.symm.pos
  have hexp_real : -(2 * q * -(1 / q / 2)) = 1 := by
    field_simp [hq_ne]
  have hexp :
      (-(2 * (q : ℂ) * (-(((1 / q : ℝ) : ℂ) / 2)))) = 1 := by
    exact_mod_cast hexp_real
  rw [sandwichedRenyiBeigiDualPath, hexp]
  exact cMatrixPosDefComplexPower_one hB

theorem sandwichedRenyiBeigiDualPath_star_mul_self_of_re_eq_zero
    {B : CMatrix b} (hB : B.PosDef) (q : ℝ) {z : ℂ} (hz : z.re = 0) :
    star (sandwichedRenyiBeigiDualPath B hB q z) *
        sandwichedRenyiBeigiDualPath B hB q z = 1 := by
  have hexp_re : (-(2 * (q : ℂ) * z)).re = 0 := by
    simp [hz]
  simpa [sandwichedRenyiBeigiDualPath] using
    cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero hB (z := -(2 * (q : ℂ) * z))
      hexp_re

/-- On the `p = ∞` boundary of the local Beigi strip, the dual path's trace
norm is exactly its `q`-power trace. -/
theorem sandwichedRenyiBeigiDualPath_traceNorm_of_re_eq_neg_half
    {B : CMatrix b} (hB : B.PosDef) (q : ℝ) {z : ℂ}
    (hz : z.re = -(1 / 2 : ℝ)) :
    traceNorm (sandwichedRenyiBeigiDualPath B hB q z) =
      psdTracePower B hB.posSemidef q := by
  have hexp_re : (-(2 * (q : ℂ) * z)).re = q := by
    simp [hz]
    ring
  simpa [sandwichedRenyiBeigiDualPath, hexp_re] using
    MatrixMap.traceNorm_cMatrixPosDefComplexPower_eq_psdTracePower_re hB
      (-(2 * (q : ℂ) * z))

/-- A `q`-unit-ball dual witness gives trace-norm control of the Beigi dual
path on the `p = ∞` boundary. -/
theorem sandwichedRenyiBeigiDualPath_traceNorm_le_one_of_re_eq_neg_half
    {B : CMatrix b} (hB : B.PosDef) {q : ℝ}
    (hBq : psdTracePower B hB.posSemidef q ≤ 1)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    traceNorm (sandwichedRenyiBeigiDualPath B hB q z) ≤ 1 := by
  rw [sandwichedRenyiBeigiDualPath_traceNorm_of_re_eq_neg_half hB q hz]
  exact hBq

/-- Normalized Beigi input path:
`‖A‖_α^(1-(2αz+α)) A^(2αz+α)`.

The scalar normalization is the standard Riesz-Thorin normalization: the path
still hits `A` at the Holder point, while its two boundary norms are scaled by
`‖A‖_α` rather than by `Tr A^α`. -/
def sandwichedRenyiBeigiNormalizedInputPath
    (A : CMatrix a) (hA : A.PosDef) (α : ℝ) (C : ℝ) (z : ℂ) : CMatrix a :=
  let e : ℂ := (2 * (α : ℂ)) * z + (α : ℂ)
  Complex.exp (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ)) •
    cMatrixPosDefComplexPower A hA e

theorem sandwichedRenyiBeigiNormalizedInputPath_differentiable
    (A : CMatrix a) (hA : A.PosDef) (α C : ℝ) :
    Differentiable ℂ (sandwichedRenyiBeigiNormalizedInputPath A hA α C) := by
  let e : ℂ → ℂ := fun z => (2 * (α : ℂ)) * z + (α : ℂ)
  have he : Differentiable ℂ e := by
    fun_prop
  have hscale : Differentiable ℂ fun z : ℂ =>
      Complex.exp (((1 : ℂ) - e z) * ((Real.log C : ℝ) : ℂ)) := by
    fun_prop
  have hpow : Differentiable ℂ fun z : ℂ => cMatrixPosDefComplexPower A hA (e z) := by
    simpa [e] using
      cMatrixPosDefComplexPower_affine_differentiable hA (2 * (α : ℂ)) (α : ℂ)
  exact matrixPath_smul_differentiable hscale hpow

theorem sandwichedRenyiBeigiNormalizedInputPath_holderTheta
    {A : CMatrix a} (hA : A.PosDef)
    {α q : ℝ} (hpq : α.HolderConjugate q) {C : ℝ} :
    sandwichedRenyiBeigiNormalizedInputPath A hA α C
        (-(((1 / q : ℝ) : ℂ) / 2)) = A := by
  have hα_ne : α ≠ 0 := ne_of_gt hpq.pos
  have hq_ne : q ≠ 0 := ne_of_gt hpq.symm.pos
  have hexp_real : 2 * α * -(1 / q / 2) + α = 1 := by
    have hsum : 1 / α + 1 / q = 1 := by
      simpa [one_div] using hpq.inv_add_inv_eq_one
    field_simp [hα_ne, hq_ne] at hsum ⊢
    nlinarith
  have hexp :
      (2 * (α : ℂ) * (-(((1 / q : ℝ) : ℂ) / 2)) + (α : ℂ)) = 1 := by
    exact_mod_cast hexp_real
  rw [sandwichedRenyiBeigiNormalizedInputPath, hexp]
  simp [cMatrixPosDefComplexPower_one hA]

/-- The normalized Beigi input path has trace norm at most its normalizing
Schatten value on the `Re z = 0` boundary. -/
theorem sandwichedRenyiBeigiNormalizedInputPath_traceNorm_le_of_re_eq_zero
    {A : CMatrix a} (hA : A.PosDef) {α C : ℝ} (hα : 0 < α)
    (hC : C = psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩) (hCpos : 0 < C)
    {z : ℂ} (hz : z.re = 0) :
    traceNorm (sandwichedRenyiBeigiNormalizedInputPath A hA α C z) ≤ C := by
  let e : ℂ := (2 * (α : ℂ)) * z + (α : ℂ)
  let scalar : ℂ := Complex.exp (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ))
  let Q : ℝ := psdTracePower A hA.posSemidef α
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have he_re : e.re = α := by
    simp [e, hz]
  have hscalar_norm : ‖scalar‖ = C ^ (1 - α) := by
    have hre :
        (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ)).re =
          (1 - α) * Real.log C := by
      simp [Complex.mul_re, he_re]
    calc
      ‖scalar‖ = Real.exp (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ)).re := by
          simp [scalar, Complex.norm_exp]
      _ = Real.exp ((1 - α) * Real.log C) := by rw [hre]
      _ = C ^ (1 - α) := by
          rw [Real.rpow_def_of_pos hCpos]
          congr 1
          ring
  have hpower_trace :
      traceNorm (cMatrixPosDefComplexPower A hA e) = Q := by
    simpa [Q, he_re] using
      MatrixMap.traceNorm_cMatrixPosDefComplexPower_eq_psdTracePower_re hA e
  have hQ_nonneg : 0 ≤ Q := by
    simpa [Q] using psdTracePower_nonneg A hA.posSemidef α
  have hC_def : C = Q ^ (1 / α) := by
    simpa [Q, psdSchattenPNorm, Internal.psdSchattenExpression] using hC
  have hQ_eq_Cpow : Q = C ^ α := by
    calc
      Q = Q ^ ((1 / α) * α) := by
          have hmul : (1 / α) * α = (1 : ℝ) := by field_simp [hα_ne]
          rw [hmul, Real.rpow_one]
      _ = (Q ^ (1 / α)) ^ α := by rw [Real.rpow_mul hQ_nonneg]
      _ = C ^ α := by rw [← hC_def]
  have hscale :=
    MatrixMap.traceNorm_complex_smul_le scalar
      (cMatrixPosDefComplexPower A hA e)
  calc
    traceNorm (sandwichedRenyiBeigiNormalizedInputPath A hA α C z)
        ≤ ‖scalar‖ * traceNorm (cMatrixPosDefComplexPower A hA e) := by
          simpa [sandwichedRenyiBeigiNormalizedInputPath, scalar, e] using hscale
    _ = C ^ (1 - α) * Q := by rw [hscalar_norm, hpower_trace]
    _ = C ^ (1 - α) * C ^ α := by rw [hQ_eq_Cpow]
    _ = C ^ ((1 - α) + α) := by rw [← Real.rpow_add hCpos]
    _ = C := by
          ring_nf
          rw [Real.rpow_one]

end State

end

end QIT
end


