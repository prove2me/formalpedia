-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P74.bsc_private_information
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:11:55.426818+00:00
-- url     : https://prove2.me/submissions/042fe1fe-9361-4130-8980-a171361d9e0f

import Definitions.hex_a5.hex_63.Def_QAlgorithms_Papers_Independent_Intakethird100_P74
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000
noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P74

private def broad_diagonalStarAlgHom {I : Type*} [Fintype I] [DecidableEq I] :
    (I → ℂ) →⋆ₐ[ℂ] Matrix I I ℂ :=
  { Matrix.diagonalAlgHom (n := I) ℂ with
    map_star' := by intro x; exact (Matrix.diagonal_conjTranspose x).symm }

private theorem broad_cfc_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (f : ℝ → ℝ) (hf : Continuous f) (x : I → ℝ) :
    cfc f (Matrix.diagonal (fun i => (x i : ℂ))) =
      Matrix.diagonal (fun i => (f (x i) : ℂ)) := by
  letI : ContinuousFunctionalCalculus ℂ (I → ℂ) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  letI : ContinuousFunctionalCalculus ℝ (I → ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let φ : (I → ℂ) →⋆ₐ[ℂ] Matrix I I ℂ := broad_diagonalStarAlgHom
  have hφ : Continuous φ := continuous_id.matrix_diagonal
  have hx : IsSelfAdjoint (fun i => (x i : ℂ)) := by
    ext i
    simp
  have hDx : IsSelfAdjoint (φ (fun i => (x i : ℂ))) := by
    exact Matrix.isHermitian_diagonal_of_self_adjoint _ hx
  have h := φ.map_cfc f (fun i => (x i : ℂ)) hf.continuousOn hφ hx hDx
  rw [cfc_map_pi (S := ℂ) f _ hf.continuousOn hx (fun i => by
    change star (x i : ℂ) = (x i : ℂ)
    simp)] at h
  have hscalar (r : ℝ) : cfc f (r : ℂ) = (f r : ℂ) := cfc_algebraMap r f
  simp only [hscalar] at h
  exact h.symm

private theorem broad_vnEntropy_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℝ) :
    vnEntropy (Matrix.diagonal (fun i => (x i : ℂ))) =
      -∑ i, x i * Real.logb 2 (x i) := by
  have hf : Continuous (fun t : ℝ => t * Real.logb 2 t) := by
    simpa only [Real.logb, mul_div_assoc] using
      Real.continuous_mul_log.div_const (Real.log 2)
  simp [vnEntropy, broad_cfc_diagonal _ hf x, Matrix.trace_diagonal, Complex.re_sum]


private theorem broad_bsc_entropy (p : ℝ) (b : Bool) :
    vnEntropy (bscOutput p b) = binEntropy2 p := by
  change vnEntropy (Matrix.diagonal (fun y => (bscProbability p b y : ℂ))) = _
  rw [broad_vnEntropy_diagonal]
  cases b <;> simp [Fintype.sum_bool, bscProbability, binEntropy2, Real.binEntropy,
    Real.logb, Real.log_inv] <;> ring

private theorem broad_bsc_average (p : ℝ) :
    (Fintype.card Bool : ℂ)⁻¹ • (∑ b, bscOutput p b) =
      Matrix.diagonal (fun _ : Bool => ((1 / 2 : ℝ) : ℂ)) := by
  ext a b
  cases a <;> cases b <;>
    simp [Fintype.sum_bool, bscOutput, bscProbability, Matrix.diagonal] <;> ring

private theorem broad_bsc_holevo (p : ℝ) :
    uniformHolevo (bscOutput p) = 1 - binEntropy2 p := by
  unfold uniformHolevo
  rw [broad_bsc_average, broad_vnEntropy_diagonal]
  have hl : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  simp [Fintype.sum_bool, broad_bsc_entropy, hl]

theorem solution (pB pE : ℝ)
    (hB0 : 0 ≤ pB) (hB1 : pB ≤ 1) (hE0 : 0 ≤ pE) (hE1 : pE ≤ 1) :
    uniformHolevo (bscOutput pB) - uniformHolevo (bscOutput pE) =
      binEntropy2 pE - binEntropy2 pB ∧
    (pB ≤ 1 / 2 → pE ≤ 1 / 2 →
      (0 < uniformHolevo (bscOutput pB) - uniformHolevo (bscOutput pE) ↔ pB < pE)) := by
  have heq : uniformHolevo (bscOutput pB) - uniformHolevo (bscOutput pE) =
      binEntropy2 pE - binEntropy2 pB := by
    rw [broad_bsc_holevo, broad_bsc_holevo]
    ring
  refine ⟨heq, ?_⟩
  intro hB hE
  rw [heq, sub_pos, binEntropy2, binEntropy2,
    div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have hBm : pB ∈ Set.Icc 0 (2 : ℝ)⁻¹ := ⟨hB0, by simpa using hB⟩
  have hEm : pE ∈ Set.Icc 0 (2 : ℝ)⁻¹ := ⟨hE0, by simpa using hE⟩
  constructor
  · intro h
    by_contra hnot
    have hle := Real.binEntropy_strictMonoOn.monotoneOn hEm hBm (le_of_not_gt hnot)
    exact (not_lt_of_ge hle) h
  · exact Real.binEntropy_strictMonoOn hBm hEm

