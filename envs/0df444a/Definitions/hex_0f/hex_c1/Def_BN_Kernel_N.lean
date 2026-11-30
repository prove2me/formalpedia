-- Prove2me | Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
-- name    : BN_Kernel_N
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:07:39.451159+00:00
-- url     : https://prove2.me/theorems/0fc16be9-2e96-5446-aaa0-10448656aa56
-- title:
--   N
-- statement:
--   Definitions and structural lemmas for N, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
set_option autoImplicit true
namespace BN
open Function Matrix Set
open scoped Matrix
noncomputable section
def fromThreeCols (c0 c1 c2 : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if j = 0 then c0 i else if j = 1 then c1 i else c2 i
def D (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fromThreeCols (Pi.single 0 1) (Pi.single 1 1) (b x)
def Dinv (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, -x ^ 2; 0, 1, -Real.sqrt 2 * x; 0, 0, 1]
def cVec (ti x : ℝ) : Fin 3 → ℝ :=
  ![1, -Real.sqrt 2 * ti, truncSq ti x]
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
def vCols : Matrix (Fin 3) (Fin k) ℝ :=
  fun r j => v (t j) r
def qcRows (x : ℝ) : Matrix (Fin k) (Fin 3) ℝ :=
  fun i s => q i * cVec (t i) x s
def W (x : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => cVec (t i) x ⬝ᵥ (D x)⁻¹ *ᵥ v (t j)
def fKernel (x t : ℝ) : ℝ :=
  t ^ 2 - (max (t - x) 0) ^ 2
def fKernelRows (x : ℝ) : Matrix (Fin k) (Fin 3) ℝ :=
  convexRowMatrix (fKernel x) t
def sqRows : Matrix (Fin k) (Fin 3) ℝ :=
  fun i j => (![1, 2 * t i, t i ^ 2] : Fin 3 → ℝ) j
end
end BN


