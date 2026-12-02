-- Prove2me | Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
-- name    : UnitaryProducts_PaperProof_PrecessingSpin
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:37:01.227159+00:00
-- url     : https://prove2.me/theorems/a4ff4feb-a078-531e-a0f7-025b5173bfe1
-- title:
--   Precessing Spin
-- statement:
--   Definitions and structural lemmas for Precessing Spin, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
namespace UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
def X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
def Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def axis (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos φ : ℂ) • X + (Real.sin φ : ℂ) • Y
theorem axis_relations (φ : ℝ) : (axis φ).IsHermitian ∧ axis φ * axis φ = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axis, X, Y, Matrix.conjTranspose_apply, Complex.conj_I,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
  · have htrig := Complex.cos_sq_add_sin_sq (φ : ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axis, X, Y, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals linear_combination htrig - Complex.sin (φ : ℂ) ^ 2 * Complex.I_sq
def step (ω ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  evol X (ω / 4) * evol Z (-ε) * evol X (ω / 4)
def family (ω θ s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (ω / 2 : ℝ) • axis (θ * s)
theorem family_hermitian (ω θ s : ℝ) : (family ω θ s).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr
    ((show IsSelfAdjoint (ω / 2 : ℝ) from rfl).smul (axis_relations _).1.isSelfAdjoint)
def solution (ω θ T t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  evol Z (θ / (2 * T) * t) * evol ((ω / 2) • X - (θ / (2 * T)) • Z) t
def xz (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := a • X + b • Z
def frameError (ω θ : ℝ) (T : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  step ω (θ / (2 * T)) ^ T - evol ((ω * T) • X - θ • Z) (1 / 2)
def familySlope (ω θ s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ω * θ / 2 : ℝ) • axis (θ * s + π / 2)
end UnitaryProducts.PaperProof.Spin


