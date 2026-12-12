-- Prove2me | Definitions.hex_28.hex_2d.Def_ECQit08
-- name    : ECQit08
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:20:22.474885+00:00
-- url     : https://prove2.me/theorems/282dc289-5523-50de-aa67-e3f7ff16d465
-- title:
--   Interpolation for orders above one
-- statement:
--   For $\alpha>1$, the three-lines theorem gives the weighted Schatten norm contraction for a quantum channel. Regularization extends the estimate to positive semidefinite inputs with positive definite reference matrices.
-- source:
--   QuAIR Team, Lean-QIT, Apache 2.0. Selected proofs adapted to Lean 4.33.1. https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/RenyiDPI/HighAlpha.lean

import Definitions.hex_6d.hex_08.Def_ECQit07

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


/-- Beigi-strip three-lines handoff for the rotated Kraus trace pairing.

This is the remaining interpolation bridge after the endpoint contractions are
available.  It does not assume the target DPI or q-ball contraction: it says
that any source-faithful scalar family on the local strip, whose middle point
is the rotated-Kraus trace pairing and whose two boundary lines are bounded by
the candidate PSD Schatten norm, gives the required trace-pairing bound. -/
theorem sandwichedRenyi_tracePairingBound_of_beigiInterpolationFamily
    (σ : State a) (_hσ : σ.matrix.PosDef)
    (τ : State b) (_hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosSemidef) {B : CMatrix b} (_hB : B.PosSemidef)
    (f : ℂ → ℂ)
    (hCpos : 0 < psdSchattenPNorm A hA ⟨α, hpq.pos⟩)
    (hd : DiffContOnCl ℂ (fun w : ℂ => f (-(w / 2)))
      (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hBounded : BddAbove ((norm ∘ (fun w : ℂ => f (-(w / 2)))) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hleft : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ),
      ‖f z‖ ≤ psdSchattenPNorm A hA ⟨α, hpq.pos⟩)
    (hright : ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      ‖f z‖ ≤ psdSchattenPNorm A hA ⟨α, hpq.pos⟩)
    (htarget :
      f (-(((1 / q : ℝ) : ℂ) / 2)) =
        ((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace) :
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re ≤
      psdSchattenPNorm A hA ⟨α, hpq.pos⟩ := by
  have hθ := holderConjugate_inv_right_mem_unit_interval hpq
  have hnorm :
      ‖f (-(((1 / q : ℝ) : ℂ) / 2))‖ ≤ psdSchattenPNorm A hA ⟨α, hpq.pos⟩ :=
    complex_three_lines_const_bound_neg_half_strip
      (f := f) (θ := 1 / q) (C := psdSchattenPNorm A hA ⟨α, hpq.pos⟩)
      hθ.1 hθ.2 hCpos hd hBounded hleft hright
  calc
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re =
        (f (-(((1 / q : ℝ) : ℂ) / 2))).re := by
          rw [htarget]
    _ ≤ ‖f (-(((1 / q : ℝ) : ℂ) / 2))‖ := Complex.re_le_norm _
    _ ≤ psdSchattenPNorm A hA ⟨α, hpq.pos⟩ := hnorm

/-- Source-faithful Beigi weighted-map version of the three-lines handoff.

This removes the remaining target-equality bookkeeping from the interpolation
step: once the weighted trace family has analytic control and endpoint bounds,
it yields the trace-pairing bound needed for the rotated-adjoint q-ball
contraction. -/
theorem sandwichedRenyi_tracePairingBound_of_weightedInterpolationFamily
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosSemidef) {B : CMatrix b} (hB : B.PosSemidef)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    (hAθ : Apath (-(((1 / q : ℝ) : ℂ) / 2)) = A)
    (hBθ : Bpath (-(((1 / q : ℝ) : ℂ) / 2)) = B)
    (hCpos : 0 < psdSchattenPNorm A hA ⟨α, hpq.pos⟩)
    (hd : DiffContOnCl ℂ
      (fun w : ℂ =>
        sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath (-(w / 2)))
      (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hBounded : BddAbove
      ((norm ∘
        (fun w : ℂ =>
          sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath (-(w / 2)))) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hleft : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z‖ ≤
        psdSchattenPNorm A hA ⟨α, hpq.pos⟩)
    (hright : ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z‖ ≤
        psdSchattenPNorm A hA ⟨α, hpq.pos⟩) :
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re ≤
      psdSchattenPNorm A hA ⟨α, hpq.pos⟩ := by
  exact sandwichedRenyi_tracePairingBound_of_beigiInterpolationFamily
    σ hσ τ hτ K α q hpq hA hB
    (sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath)
    hCpos hd hBounded hleft hright
    (sandwichedRenyiWeightedTraceFamily_holderTheta_target
      σ hσ τ hτ K α q hpq Apath Bpath A B hAθ hBθ)

/-- Normalized concrete Beigi-path handoff from endpoint estimates to the
trace-pairing bound.

Compared with `sandwichedRenyi_tracePairingBound_of_beigiPaths`, the input path
is scaled by the Schatten `α`-norm of `A`.  This is the source-faithful
normalization used in the Beigi weighted-`L_p` proof: the lower endpoint is
bounded by `||A||_α` rather than by `Tr(A^α)`. -/
theorem sandwichedRenyi_tracePairingBound_of_normalizedBeigiPaths
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosDef) {B : CMatrix b} (hB : B.PosDef)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩)
    (hBounded : BddAbove
      ((norm ∘
        (fun w : ℂ =>
          sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
            (sandwichedRenyiBeigiNormalizedInputPath A hA α
              (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
            (sandwichedRenyiBeigiDualPath B hB q) (-(w / 2)))) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hleft : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α
            (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
          (sandwichedRenyiBeigiDualPath B hB q) z‖ ≤
        psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩)
    (hright : ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α
            (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
          (sandwichedRenyiBeigiDualPath B hB q) z‖ ≤
        psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩) :
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re ≤
      psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ := by
  exact sandwichedRenyi_tracePairingBound_of_weightedInterpolationFamily
    σ hσ τ hτ K α q hpq hA.posSemidef hB.posSemidef
    (sandwichedRenyiBeigiNormalizedInputPath A hA α
      (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
    (sandwichedRenyiBeigiDualPath B hB q)
    (sandwichedRenyiBeigiNormalizedInputPath_holderTheta hA hpq)
    (sandwichedRenyiBeigiDualPath_holderTheta hB hpq)
    hCpos
    (sandwichedRenyiWeightedTraceFamily_diffContOnCl_normalizedBeigiPaths
      σ hσ τ hτ K A hA B hB α q (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
    hBounded hleft hright

/-- Normalized Beigi trace-pairing bound from the two endpoint estimates, with
the `p = ∞` endpoint isolated as the weighted-map scaled-contraction theorem.

This is the source-aligned bridge immediately before the final
Riesz-Thorin/Beigi contraction step: it discharges analyticity and the complete
`p = 1` boundary, and it discharges the dual-path part of the `p = ∞`
boundary from the `q`-unit-ball hypothesis. -/
theorem sandwichedRenyi_tracePairingBound_of_normalizedBeigi_weightedEndpoint
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosDef) {B : CMatrix b} (hB : B.PosDef)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1)
    (hBounded : BddAbove
      ((norm ∘
        (fun w : ℂ =>
          sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
            (sandwichedRenyiBeigiNormalizedInputPath A hA α
              (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
            (sandwichedRenyiBeigiDualPath B hB q) (-(w / 2)))) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hWeightedEndpoint :
      ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
        Matrix.conjTranspose (((psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ : ℂ)⁻¹) •
            sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
              (sandwichedRenyiBeigiNormalizedInputPath A hA α
                (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩) z)) *
          (((psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ : ℂ)⁻¹) •
            sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
              (sandwichedRenyiBeigiNormalizedInputPath A hA α
                (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩) z)) ≤ 1) :
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re ≤
      psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ := by
  exact sandwichedRenyi_tracePairingBound_of_normalizedBeigiPaths
    σ hσ τ hτ K α q hpq hA hB hCpos hBounded
    (sandwichedRenyiWeightedTraceFamily_normalizedBeigi_left_bound_of_pos
      σ hσ τ hτ K hTP A hA B hB hpq.pos hCpos)
    (sandwichedRenyiWeightedTraceFamily_normalizedBeigi_right_bound_of_scaled_contraction
      σ hσ τ hτ K A hA B hB hpq.pos hCpos hBq hWeightedEndpoint)

/-- Normalized Beigi trace-pairing bound with the `p = ∞` weighted endpoint
fully discharged.

The only remaining analytic side condition is the standard closed-strip
boundedness hypothesis required by the local Hadamard three-lines theorem. -/
theorem sandwichedRenyi_tracePairingBound_of_normalizedBeigi
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosDef) {B : CMatrix b} (hB : B.PosDef)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1)
    (hBounded : BddAbove
      ((norm ∘
        (fun w : ℂ =>
          sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
            (sandwichedRenyiBeigiNormalizedInputPath A hA α
              (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
            (sandwichedRenyiBeigiDualPath B hB q) (-(w / 2)))) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 1)) :
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re ≤
      psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ := by
  exact sandwichedRenyi_tracePairingBound_of_normalizedBeigi_weightedEndpoint
    σ hσ τ hτ K hTP α q hpq hA hB hCpos hBq hBounded
    (fun z hz =>
      sandwichedRenyiWeightedMapComplex_normalizedBeigi_scaled_contraction_of_re_eq_neg_half
        σ hσ τ hτ K hτK hA α
        (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩) hCpos
        (by simpa using hz))

/-- Normalized Beigi trace-pairing bound with all endpoint and closed-strip
analytic side conditions discharged.

This is the source-faithful α > 1 interpolation trace-pairing theorem in the
current full-rank/PosDef domain. It no longer assumes the target DPI, the
rotated-adjoint `q`-ball contraction, or an external boundedness hypothesis. -/
theorem sandwichedRenyi_tracePairingBound_of_normalizedBeigi_closedStrip
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosDef) {B : CMatrix b} (hB : B.PosDef)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1) :
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re ≤
      psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ := by
  exact sandwichedRenyi_tracePairingBound_of_normalizedBeigi
    σ hσ τ hτ K hTP hτK α q hpq hA hB hCpos hBq
    (sandwichedRenyiWeightedTraceFamily_normalizedBeigi_bddAbove_closedStrip
      σ hσ τ hτ K A hA B hB α q (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))

/-- Channel-specialized positive-definite Beigi trace-pairing bound.

For a Kraus realization of a channel and a full-rank input reference whose
output reference is also full-rank, the source-faithful Beigi weighted-map
interpolation proves the trace-pairing bound for positive-definite input and
output witnesses. The remaining gap to the full rotated-adjoint `q`-ball
theorem is the PSD closure/regularization from positive-definite witnesses to
all positive semidefinite witnesses. -/
theorem sandwichedRenyiRotatedKraus_tracePairingBound_of_posDef
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosDef) {B : CMatrix b} (hB : B.PosDef)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1) :
    (((MatrixMap.ofKraus
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) A) *
        B).trace).re ≤
      psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ := by
  have : Nonempty a := σ.nonempty
  have hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ :=
    psdSchattenPNorm_pos_of_posDef hA
  have hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K) := by
    rw [← hK]
    exact Φ.tracePreserving
  have hτK : MatrixMap.ofKraus K σ.matrix = (Φ.applyState σ).matrix := by
    rw [← hK]
    rfl
  exact sandwichedRenyi_tracePairingBound_of_normalizedBeigi_closedStrip
    σ hσ (Φ.applyState σ) hσΦ K hTP hτK α q hpq
    hA hB hCpos hBq

/-- Positive-definite Beigi trace-pairing bound applied to a regularized PSD
input witness.

For arbitrary PSD input test `A`, the source-faithful positive-definite
interpolation theorem controls the trace pairing after replacing `A` by
`A + ε I`.  This is the concrete regularization bridge needed before the final
PSD closure/continuity step in the α > 1 rotated-adjoint `q`-ball proof. -/
theorem sandwichedRenyiRotatedKraus_tracePairingBound_of_regularizedInput
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosSemidef) {B : CMatrix b} (hB : B.PosDef)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    (((MatrixMap.ofKraus
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) A) *
        B).trace).re ≤
      psdSchattenPNorm (A + ε • (1 : CMatrix a))
        (cMatrix_posSemidef_add_pos_smul_one_posDef hA hε).posSemidef
        ⟨α, hpq.pos⟩ := by
  let L : κ → Matrix b a ℂ :=
    sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α
  let Aε : CMatrix a := A + ε • (1 : CMatrix a)
  have hAε : Aε.PosDef := by
    simpa [Aε] using cMatrix_posSemidef_add_pos_smul_one_posDef hA hε
  have hA_le : A ≤ Aε := by
    simpa [Aε] using cMatrix_le_add_pos_smul_one (a := a) (A := A) hε
  have hTA_le : MatrixMap.ofKraus L A ≤ MatrixMap.ofKraus L Aε := by
    rw [Matrix.le_iff] at hA_le ⊢
    have hpos :
        (MatrixMap.ofKraus L (Aε - A)).PosSemidef :=
      MatrixMap.ofKraus_mapsPositive L (Aε - A) hA_le
    simpa [map_sub] using hpos
  have htrace_order :
      (((MatrixMap.ofKraus L A) * B).trace).re ≤
        (((MatrixMap.ofKraus L Aε) * B).trace).re := by
    have hcomm_left :
        (((MatrixMap.ofKraus L A) * B).trace).re =
          ((B * MatrixMap.ofKraus L A).trace).re := by
      rw [Matrix.trace_mul_comm]
    have hcomm_right :
        (((MatrixMap.ofKraus L Aε) * B).trace).re =
          ((B * MatrixMap.ofKraus L Aε).trace).re := by
      rw [Matrix.trace_mul_comm]
    rw [hcomm_left, hcomm_right]
    exact cMatrix_trace_mul_le_of_le_posSemidef_left (W := B)
      (A := MatrixMap.ofKraus L A)
      (B := MatrixMap.ofKraus L Aε) hB.posSemidef hTA_le
  have hbeigi :
      (((MatrixMap.ofKraus
          (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) Aε) *
          B).trace).re ≤
        psdSchattenPNorm Aε hAε.posSemidef ⟨α, hpq.pos⟩ := by
    simpa [L, Aε] using
      sandwichedRenyiRotatedKraus_tracePairingBound_of_posDef
        K σ Φ hK hσ hσΦ α q hpq hAε hB hBq
  exact htrace_order.trans (by simpa [L, Aε] using hbeigi)

/-- Beigi trace-pairing bound for regularized input and normalized regularized
output witnesses.

Starting from arbitrary PSD test matrices `A` and `B`, this theorem replaces
`A` by `A + ε I`, replaces `B` by `B + δ I`, normalizes the latter into the
positive `q`-unit sphere, and then applies the source-faithful positive-definite
Beigi interpolation theorem.  The remaining step to the full PSD handoff is the
limit as `ε, δ → 0`. -/
theorem sandwichedRenyiRotatedKraus_tracePairingBound_of_regularizedInputOutput
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosSemidef)
    {B : CMatrix b} (hB : B.PosSemidef)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let Bδ : CMatrix b := B + δ • (1 : CMatrix b)
    let scale : ℝ := (psdTracePower Bδ
      (cMatrix_posSemidef_add_pos_smul_one_posDef hB hδ).posSemidef q) ^ (-(1 / q))
    (((MatrixMap.ofKraus
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) A) *
        (scale • Bδ : CMatrix b)).trace).re ≤
      psdSchattenPNorm (A + ε • (1 : CMatrix a))
        (cMatrix_posSemidef_add_pos_smul_one_posDef hA hε).posSemidef
        ⟨α, hpq.pos⟩ := by
  have : Nonempty b := (Φ.applyState σ).nonempty
  intro Bδ scale
  have hBδ : Bδ.PosDef := by
    simpa [Bδ] using cMatrix_posSemidef_add_pos_smul_one_posDef hB hδ
  have hSpos :
      0 < psdTracePower Bδ hBδ.posSemidef q := by
    exact psdTracePower_pos_of_ne_zero Bδ hBδ.posSemidef (by
      intro hzero
      have htr : (0 : ℂ) < Bδ.trace := Matrix.PosDef.trace_pos hBδ
      rw [hzero] at htr
      simp at htr)
  have hscale_pos : 0 < scale := by
    exact Real.rpow_pos_of_pos hSpos (-(1 / q))
  have hscale_nonneg : 0 ≤ scale := le_of_lt hscale_pos
  have hscaledB : (scale • Bδ : CMatrix b).PosDef :=
    Matrix.PosDef.smul hBδ hscale_pos
  have hscaledBq :
      psdTracePower (scale • Bδ : CMatrix b) hscaledB.posSemidef q ≤ 1 := by
    have heq :=
      psdTracePower_normalized_real_smul_eq_one_of_posDef hBδ hpq.symm.pos
    exact le_of_eq (by
      simpa [scale] using heq)
  exact
    sandwichedRenyiRotatedKraus_tracePairingBound_of_regularizedInput
      K σ Φ hK hσ hσΦ α q hpq hA hscaledB hscaledBq hε

/-- PSD `q`-sphere trace-pairing bound obtained by closing the positive-definite
Beigi interpolation theorem under input/output identity regularization.

This removes the positive-definite witness assumption from
`sandwichedRenyiRotatedKraus_tracePairingBound_of_posDef` for the normalized
output `q`-sphere. It is the first nontrivial PSD closure step toward the full
rotated-adjoint `q`-ball contraction. -/
theorem sandwichedRenyiRotatedKraus_tracePairingBound_of_psdTracePower_eq_one
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α q : ℝ) (hα_gt_one : 1 < α) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosSemidef)
    {B : CMatrix b} (hB : B.PosSemidef)
    (hBq : psdTracePower B hB q = 1) :
    (((MatrixMap.ofKraus
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) A) *
        B).trace).re ≤
      psdSchattenPNorm A hA ⟨α, lt_trans zero_lt_one hα_gt_one⟩ := by
  let L : κ → Matrix b a ℂ :=
    sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α
  let TA : CMatrix b := MatrixMap.ofKraus L A
  have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt_one
  have hδlimit : Filter.Tendsto
      (fun δ : ℝ =>
        let Bδ : CMatrix b := B + δ • (1 : CMatrix b)
        let scale : ℝ := ((CFC.rpow Bδ q).trace.re) ^ (-(1 / q))
        ((TA * (scale • Bδ : CMatrix b)).trace).re)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((TA * B).trace.re)) := by
    have hBnorm :=
      cMatrix_normalized_regularized_tendsto_of_psdTracePower_eq_one
        hB hpq.symm.pos hBq
    have hcont : Continuous fun M : CMatrix b => ((TA * M).trace).re := by
      fun_prop
    exact hcont.tendsto B |>.comp hBnorm
  have hleft_le_regularizedInput
      {ε : ℝ} (hε : 0 < ε) :
      ((TA * B).trace).re ≤
        psdSchattenPNorm (A + ε • (1 : CMatrix a))
          (cMatrix_posSemidef_add_pos_smul_one_posDef hA hε).posSemidef
          ⟨α, hα_pos⟩ := by
    exact le_of_tendsto hδlimit (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hreg :=
        sandwichedRenyiRotatedKraus_tracePairingBound_of_regularizedInputOutput
          K σ Φ hK hσ hσΦ α q hpq hA hB hε hδ
      simpa [L, TA, psdTracePower] using hreg)
  have hRtrace :=
    cMatrix_rpow_trace_re_tendsto_add_pos_smul_one hA hα_pos
  have hR : Filter.Tendsto
      (fun ε : ℝ =>
        ((CFC.rpow (A + ε • (1 : CMatrix a)) α).trace.re) ^ (1 / α))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (psdSchattenPNorm A hA ⟨α, hα_pos⟩)) := by
    have hcont : ContinuousAt
        (fun x : ℝ => x ^ (1 / α))
        ((CFC.rpow A α).trace.re) :=
      Real.continuousAt_rpow_const
        ((CFC.rpow A α).trace.re) (1 / α)
        (Or.inr (le_of_lt (one_div_pos.mpr hα_pos)))
    have h := hcont.tendsto.comp hRtrace
    simpa [psdSchattenPNorm, Internal.psdSchattenExpression, psdTracePower,
      Function.comp_def] using h
  exact ge_of_tendsto hR (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h := hleft_le_regularizedInput hε
    simpa [psdSchattenPNorm, Internal.psdSchattenExpression, psdTracePower] using h)

/-- PSD `q`-ball trace-pairing bound for the Beigi weighted rotated Kraus map.

The `q`-sphere result gives the bound for normalized output witnesses. A
nonzero witness in the `q`-unit ball is scaled up to the `q`-sphere; PSD
monotonicity of the trace pairing then returns the original witness. -/
theorem sandwichedRenyiRotatedKraus_tracePairingBound_of_psdTracePower_le_one
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α q : ℝ) (hα_gt_one : 1 < α) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosSemidef)
    {B : CMatrix b} (hB : B.PosSemidef)
    (hBq : psdTracePower B hB q ≤ 1) :
    (((MatrixMap.ofKraus
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) A) *
        B).trace).re ≤
      psdSchattenPNorm A hA ⟨α, lt_trans zero_lt_one hα_gt_one⟩ := by
  classical
  let L : κ → Matrix b a ℂ :=
    sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α
  let TA : CMatrix b := MatrixMap.ofKraus L A
  by_cases hBzero : B = 0
  · have htrace_zero : ((TA * B).trace).re = 0 := by
      simp [hBzero]
    rw [htrace_zero]
    exact psdSchattenPNorm_nonneg A hA ⟨α, lt_trans zero_lt_one hα_gt_one⟩
  · let scale : ℝ := (psdTracePower B hB q) ^ (-(1 / q))
    let Bn : CMatrix b := scale • B
    have hq_pos : 0 < q := hpq.symm.pos
    have hSpos : 0 < psdTracePower B hB q :=
      psdTracePower_pos_of_ne_zero B hB hBzero
    have hscale_nonneg : 0 ≤ scale := by
      exact Real.rpow_nonneg (le_of_lt hSpos) (-(1 / q))
    have hBn : Bn.PosSemidef := by
      simpa [Bn] using Matrix.PosSemidef.smul hB hscale_nonneg
    have hBnq : psdTracePower Bn hBn q = 1 := by
      simpa [scale, Bn] using
        psdTracePower_normalized_real_smul_eq_one_of_ne_zero hB hBzero hq_pos
    have hbound_Bn :
        ((TA * Bn).trace).re ≤
          psdSchattenPNorm A hA ⟨α, lt_trans zero_lt_one hα_gt_one⟩ := by
      simpa [L, TA, Bn] using
        sandwichedRenyiRotatedKraus_tracePairingBound_of_psdTracePower_eq_one
          K σ Φ hK hσ hσΦ α q hα_gt_one hpq hA hBn hBnq
    have hscale_ge_one : 1 ≤ scale := by
      have hSle : psdTracePower B hB q ≤ 1 := hBq
      have hnonpos : -(1 / q) ≤ 0 := by
        exact neg_nonpos.mpr (one_div_nonneg.mpr (le_of_lt hq_pos))
      simpa [scale] using
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hSpos hSle hnonpos
    have hB_le_Bn : B ≤ Bn := by
      rw [Matrix.le_iff]
      have hdiff : (Bn - B).PosSemidef := by
        have hcoeff : 0 ≤ scale - 1 := sub_nonneg.mpr hscale_ge_one
        have hscaled : ((scale - 1) • B : CMatrix b).PosSemidef :=
          Matrix.PosSemidef.smul hB hcoeff
        have hdiff_eq : Bn - B = (scale - 1) • B := by
          calc
            Bn - B = scale • B - (1 : ℝ) • B := by
              simp [Bn]
            _ = (scale - 1) • B := by
              rw [← sub_smul]
        simpa [hdiff_eq] using hscaled
      simpa [sub_eq_add_neg] using hdiff
    have hTA : TA.PosSemidef := by
      simpa [TA] using MatrixMap.ofKraus_mapsPositive L A hA
    have htrace_le :
        ((TA * B).trace).re ≤ ((TA * Bn).trace).re :=
      cMatrix_trace_mul_le_of_le_posSemidef_left (W := TA) (A := B) (B := Bn) hTA hB_le_Bn
    exact htrace_le.trans hbound_Bn

/-- The explicit input-side Holder witness is the Heisenberg adjoint of the
rotated Kraus family.

This is the algebraic normalization step for the α > 1 proof route: the
remaining hard theorem is the Schatten `q`-contraction of this rotated adjoint.
-/
theorem sandwichedRenyiKrausAdjointInputWitness_eq_rotatedKrausAdjoint
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (Φ : Channel a b) (B : CMatrix b) (α : ℝ) :
    sandwichedRenyiKrausAdjointInputWitness σ Φ K B α =
      MatrixMap.krausAdjoint
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix b := CFC.rpow (Φ.applyState σ).matrix s
  let D : CMatrix a := CFC.rpow σ.matrix (-s)
  have hCstar : Matrix.conjTranspose C = C := by
    exact (State.rpowMatrix_posSemidef (Φ.applyState σ) s).isHermitian.eq
  have hDstar : Matrix.conjTranspose D = D := by
    exact (State.rpowMatrix_posSemidef σ (-s)).isHermitian.eq
  have hCstar' :
      Matrix.conjTranspose (CFC.rpow (Φ.applyState σ).matrix s) =
        CFC.rpow (Φ.applyState σ).matrix s := by
    simpa [C] using hCstar
  have hDstar' :
      Matrix.conjTranspose (CFC.rpow σ.matrix (-s)) =
        CFC.rpow σ.matrix (-s) := by
    simpa [D] using hDstar
  have hCstar'' :
      Matrix.conjTranspose (CFC.rpow (Φ.applyState σ).matrix ((1 - α) / (2 * α))) =
        CFC.rpow (Φ.applyState σ).matrix ((1 - α) / (2 * α)) := by
    simpa [s] using hCstar'
  have hDstar'' :
      Matrix.conjTranspose (CFC.rpow σ.matrix (-((1 - α) / (2 * α)))) =
        CFC.rpow σ.matrix (-((1 - α) / (2 * α))) := by
    simpa [s] using hDstar'
  ext i j
  simp only [sandwichedRenyiKrausAdjointInputWitness, sandwichedRenyiRotatedKraus,
    sandwichedRenyiHolderDualEffect, MatrixMap.krausAdjoint, Matrix.conjTranspose_mul]
  rw [hCstar'', hDstar'']
  simp [Matrix.mul_assoc, Finset.mul_sum, Finset.sum_mul]

/-- Trace-pairing criterion for the rotated-adjoint `q`-unit-ball contraction.

This is the noncommutative Schatten-duality handoff for the α > 1 proof route:
to show that the rotated Heisenberg adjoint maps a positive output witness into
the input `q`-unit ball, it is enough to prove the matching trace-pairing bound
against every positive input test operator. The remaining mathematical content
is exactly that interpolation trace-pairing bound. -/
theorem sandwichedRenyiRotatedKrausAdjoint_qBall_of_tracePairingBound
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (τ : State b) (α q : ℝ) (hpq : α.HolderConjugate q)
    {B : CMatrix b} (hB : B.PosSemidef)
    (hbound : ∀ A : CMatrix a, ∀ hA : A.PosSemidef,
      (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) *
          B).trace).re ≤ psdSchattenPNorm A hA ⟨α, hpq.pos⟩) :
    psdTracePower
        (MatrixMap.krausAdjoint (sandwichedRenyiRotatedKraus σ τ K α) B)
        (MatrixMap.krausAdjoint_mapsPositive
          (sandwichedRenyiRotatedKraus σ τ K α) B hB) q ≤
      1 := by
  let L : κ → Matrix b a ℂ := sandwichedRenyiRotatedKraus σ τ K α
  exact
    psdTracePower_le_one_of_trace_mul_le_psdSchattenPNorm
      (MatrixMap.krausAdjoint_mapsPositive L B hB) hpq
      (fun A hA => by
        have hdual := MatrixMap.ofKraus_trace_duality L A B
        have htrace :
            ((A * MatrixMap.krausAdjoint L B).trace).re =
              (((MatrixMap.ofKraus L A) * B).trace).re :=
          (congrArg Complex.re hdual).symm
        rw [htrace]
        exact hbound A hA)

/-- Beigi weighted-map `q`-unit-ball contraction for the rotated Heisenberg
adjoint, in the full-rank reference domain.

This is the first non-circular channel-specific contraction theorem in the
α > 1 DPI route: the proof uses the normalized PSD trace-pairing theorem and
Schatten duality, not a DPI or contraction hypothesis. -/
theorem sandwichedRenyiRotatedKrausAdjoint_qBall_of_beigi
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α q : ℝ) (hα_gt_one : 1 < α) (hpq : α.HolderConjugate q)
    {B : CMatrix b} (hB : B.PosSemidef)
    (hBq : psdTracePower B hB q ≤ 1) :
    psdTracePower
        (MatrixMap.krausAdjoint
          (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B)
        (MatrixMap.krausAdjoint_mapsPositive
          (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B hB) q ≤
      1 := by
  exact
    sandwichedRenyiRotatedKrausAdjoint_qBall_of_tracePairingBound
      K σ (Φ.applyState σ) α q hpq hB
      (fun A hA =>
        sandwichedRenyiRotatedKraus_tracePairingBound_of_psdTracePower_le_one
          K σ Φ hK hσ hσΦ α q hα_gt_one hpq hA hB hBq)

/-- Exact witness transport identity for the α > 1 Holder route.

The output trace pairing is rewritten as a trace pairing against the input
sandwiched inner operator with the explicit pulled-back input witness. The only
missing step for the full α > 1 theorem is proving this witness satisfies the
required `q`-unit-ball power-trace bound. -/
theorem sandwichedRenyi_inner_trace_eq_inputWitness
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (ρ σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (B : CMatrix b) (α : ℝ) :
    ((sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α * B).trace).re =
      (sandwichedRenyiInner ρ σ α *
        sandwichedRenyiKrausAdjointInputWitness σ Φ K B α).trace.re := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix a := CFC.rpow σ.matrix s
  let D : CMatrix a := CFC.rpow σ.matrix (-s)
  let E : CMatrix a :=
    MatrixMap.krausAdjoint K
      (sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α)
  have hCD : C * D = 1 := by
    simpa [C, D] using
      (CFC.rpow_mul_rpow_neg (a := σ.matrix) s
        (ha := Matrix.PosDef.isStrictlyPositive hσ))
  have hDC : D * C = 1 := by
    simpa [C, D] using
      (CFC.rpow_neg_mul_rpow (a := σ.matrix) s
        (ha := Matrix.PosDef.isStrictlyPositive hσ))
  have hinput :
      (sandwichedRenyiInner ρ σ α *
        sandwichedRenyiKrausAdjointInputWitness σ Φ K B α).trace =
        (ρ.matrix * E).trace := by
    change (((C * ρ.matrix * C) * (D * E * D)).trace) =
      (ρ.matrix * E).trace
    calc
      ((C * ρ.matrix * C) * (D * E * D)).trace =
          (C * (ρ.matrix * E) * D).trace := by
          congr 1
          calc
            (C * ρ.matrix * C) * (D * E * D) =
                C * ρ.matrix * (C * D) * E * D := by
                noncomm_ring
            _ = C * ρ.matrix * 1 * E * D := by rw [hCD]
            _ = C * (ρ.matrix * E) * D := by noncomm_ring
      _ = ((D * C) * (ρ.matrix * E)).trace := by
          exact Matrix.trace_mul_cycle C (ρ.matrix * E) D
      _ = (ρ.matrix * E).trace := by
          rw [hDC, Matrix.one_mul]
  have houtput :=
    sandwichedRenyi_inner_trace_eq_krausAdjoint_holderDualEffect
      K ρ σ Φ hK B α
  simpa [E] using houtput.trans (congrArg Complex.re hinput.symm)

/-- Trace-pairing bound obtained from the rotated-Kraus adjoint `q`-unit-ball
contraction.

This is the exact handoff from the noncommutative interpolation theorem to the
current `psdSchattenPNorm` variational interface: once the rotated adjoint sends
every positive output `q`-unit-ball witness to a positive input `q`-unit-ball
witness, Holder's variational bound gives the trace-pairing estimate required
for α > 1 DPI. -/
theorem sandwichedRenyi_traceHolderUnitBall_le_of_rotatedKrausAdjoint_qBall
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (ρ σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (α q : ℝ) (hpq : α.HolderConjugate q)
    (hrotated :
      ∀ B : CMatrix b, ∀ hB : B.PosSemidef,
        psdTracePower B hB q ≤ 1 →
          psdTracePower
            (MatrixMap.krausAdjoint
              (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B)
            (MatrixMap.krausAdjoint_mapsPositive
              (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B hB)
            q ≤ 1)
    (B : CMatrix b) (hB : B.PosSemidef)
    (hBq : psdTracePower B hB q ≤ 1) :
    ((sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α * B).trace).re ≤
      psdSchattenPNorm (sandwichedRenyiInner ρ σ α)
        (sandwichedRenyiInner_posSemidef ρ σ α) ⟨α, hpq.pos⟩ := by
  have htrace :=
    sandwichedRenyi_inner_trace_eq_inputWitness K ρ σ Φ hK hσ B α
  have hinput_eq :=
    sandwichedRenyiKrausAdjointInputWitness_eq_rotatedKrausAdjoint
      K σ Φ B α
  rw [htrace, hinput_eq]
  exact
    posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one
      (sandwichedRenyiInner_posSemidef ρ σ α)
      (MatrixMap.krausAdjoint_mapsPositive
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B hB)
      hpq (le_of_lt hpq.symm.lt)
      (hrotated B hB hBq)

/-- α > 1 Beigi-route trace-power contraction for arbitrary input states and
positive-definite references.

This is the numeric core behind the logarithmic high-`α` DPI.  Unlike the
real-valued `sandwichedRenyi` wrapper below, it does not require the input
state or the output state to be positive definite; the new positivity side
conditions come only from the positive-definite references. -/
theorem sandwichedRenyiInner_tracePower_le_of_one_lt_channel
    (ρ σ : State a) (Φ : Channel a b)
    (hσ : σ.matrix.PosDef)
    (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α : ℝ) (hα_gt_one : 1 < α) :
    psdTracePower (sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α)
        (sandwichedRenyiInner_posSemidef (Φ.applyState ρ) (Φ.applyState σ) α) α ≤
      psdTracePower (sandwichedRenyiInner ρ σ α)
        (sandwichedRenyiInner_posSemidef ρ σ α) α := by
  classical
  obtain ⟨K, hK⟩ :=
    MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive
  let q : ℝ := Real.conjExponent α
  have hpq : α.HolderConjugate q :=
    Real.HolderConjugate.conjExponent hα_gt_one
  have hnorm :
      psdSchattenPNorm
          (sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α)
          (sandwichedRenyiInner_posSemidef (Φ.applyState ρ) (Φ.applyState σ) α)
          ⟨α, lt_trans zero_lt_one hα_gt_one⟩ ≤
        psdSchattenPNorm (sandwichedRenyiInner ρ σ α)
          (sandwichedRenyiInner_posSemidef ρ σ α)
          ⟨α, lt_trans zero_lt_one hα_gt_one⟩ :=
    psdSchattenPNorm_le_of_traceHolderUnitBall_le
      (sandwichedRenyiInner_posSemidef (Φ.applyState ρ) (Φ.applyState σ) α)
      (sandwichedRenyiInner_posSemidef ρ σ α)
      hpq
      (fun B hB hBq =>
        sandwichedRenyi_traceHolderUnitBall_le_of_rotatedKrausAdjoint_qBall
          K ρ σ Φ hK hσ α q hpq
          (fun B hB hBq =>
            sandwichedRenyiRotatedKrausAdjoint_qBall_of_beigi
              K σ Φ hK hσ hσΦ α q hα_gt_one hpq hB hBq)
          B hB hBq)
  exact
    psdTracePower_le_of_psdSchattenPNorm_le
      (sandwichedRenyiInner_posSemidef (Φ.applyState ρ) (Φ.applyState σ) α)
      (sandwichedRenyiInner_posSemidef ρ σ α)
      (lt_trans zero_lt_one hα_gt_one)
      (sandwichedRenyiInner_psdTracePower_pos_of_reference_posDef
        (Φ.applyState ρ) (Φ.applyState σ) hσΦ α)
      (sandwichedRenyiInner_psdTracePower_pos_of_reference_posDef ρ σ hσ α)
      hnorm

end State

end

end QIT
end


