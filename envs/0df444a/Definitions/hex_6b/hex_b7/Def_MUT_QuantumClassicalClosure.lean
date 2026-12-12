-- Prove2me | Definitions.hex_6b.hex_b7.Def_MUT_QuantumClassicalClosure
-- name    : MUT_QuantumClassicalClosure
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:37:09.488184+00:00
-- url     : https://prove2.me/theorems/6bb77cba-f099-51a1-8977-0030078fad9e
-- title:
--   Diagonal observations and the classical chain extracted from Kraus channels
-- statement:
--   Basis dephasing, real diagonal populations, the transition kernel extracted from a genuine finite Kraus channel, and quantum versus classical finite-time evolutions. Existing density matrices, Kraus channels and trace norm are imported unchanged.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B25 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . Finite-dimensional, finite-time, task-relative specification (2026-12-02).

import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Data.Fintype.Prod
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open scoped BigOperators Matrix
noncomputable section
namespace MindUploadingTheory
def MUT_dephase {I : Type} [DecidableEq I] (X : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => X i i)
def MUT_populations {I : Type} (X : Matrix I I ℂ) (i : I) : ℝ := (X i i).re
def MUT_classicalKernel {I : Type} [Fintype I] [DecidableEq I]
    (N : WildeQIT.QChannel I I) (i j : I) : ℝ :=
  (N.apply (Matrix.single i i 1) j j).re
def MUT_classicalStep {I : Type} [Fintype I] [DecidableEq I]
    (N : WildeQIT.QChannel I I) (p : I → ℝ) (j : I) : ℝ :=
  ∑ i, p i * MUT_classicalKernel N i j
def MUT_quantumRun {I : Type} [Fintype I] [DecidableEq I]
    (N : ℕ → WildeQIT.QChannel I I) (rho : Matrix I I ℂ) :
    ℕ → Matrix I I ℂ
  | 0 => rho
  | t + 1 => (N t).apply (MUT_quantumRun N rho t)
def MUT_classicalRun {I : Type} [Fintype I] [DecidableEq I]
    (N : ℕ → WildeQIT.QChannel I I) (p : I → ℝ) : ℕ → I → ℝ
  | 0 => p
  | t + 1 => MUT_classicalStep (N t) (MUT_classicalRun N p t)
def MUT_diagonalLaw {I : Type} [DecidableEq I] (p : I → ℝ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => (p i : ℂ))
end MindUploadingTheory


