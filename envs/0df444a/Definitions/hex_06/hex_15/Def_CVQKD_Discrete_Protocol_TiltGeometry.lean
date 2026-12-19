-- Prove2me | Definitions.hex_06.hex_15.Def_CVQKD_Discrete_Protocol_TiltGeometry
-- name    : CVQKD_Discrete_Protocol_TiltGeometry
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:40.610543+00:00
-- url     : https://prove2.me/theorems/0615ad7d-1549-5842-bef8-3d98ca735138
-- title:
--   CVQKD definitions for Discrete / Protocol / TiltGeometry
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.TiltGeometry` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The two-bank affine score tilt preserves the full matrix ball. Specifically, it provides `M2`, `M4`, `bank`, `bank_star`, `corner`, `corner_add`, `corner_bank`, `corner_mul`, `corner_smul`, `corner_star`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.TiltGeometry` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/TiltGeometry.lean#L16-L108

import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! The two-bank affine score tilt preserves the full matrix ball. -/

set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder ComplexConjugate
namespace CVQKD.Discrete
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev M4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

def corner (w : ℂ) : M2 := Matrix.diagonal ![w,0]
def bank (u : ℝ) : M2 := Matrix.diagonal ![(u:ℂ),1]
def scaling (u v : ℝ) : M4 := fromBlocks (bank u) 0 0 (bank v)
def shifted (u v : ℝ) (w : ℂ) (X : M2) : M2 := bank u * (X + corner w) * bank v
def mixed (X Y : M2) : M4 := fromBlocks 1 (-Y) (-Xᴴ) 1
def tilted (p q : ℝ) (w : ℂ) (X Y : M2) : M4 :=
  fromBlocks (bank p) (-(Y + corner w)) (-(X + corner w)ᴴ) (bank q)

theorem bank_star (u : ℝ) : (bank u)ᴴ = bank u := by
  ext i j
  all_goals fin_cases i <;> fin_cases j <;> simp [bank]

theorem scale_det (u v : ℝ) : (scaling u v).det = (↑(u*v) : ℂ) := by
  simp [scaling,bank,det_diagonal,Fin.prod_univ_succ]

theorem corner_star (w : ℂ) : (corner w)ᴴ = corner (conj w) := by
  ext i j
  all_goals fin_cases i <;> fin_cases j <;> simp [corner]

theorem corner_mul (z w : ℂ) : corner z * corner w = corner (z*w) := by
  unfold corner
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

theorem corner_add (z w : ℂ) : corner z + corner w = corner (z+w) := by
  unfold corner
  rw [diagonal_add]
  congr 1
  funext i
  fin_cases i <;> simp

theorem corner_smul (s : ℝ) (w : ℂ) : s • corner w = corner ((s:ℂ)*w) := by
  ext i j
  all_goals fin_cases i <;> fin_cases j <;> simp [corner,Complex.real_smul]

theorem corner_bank (s : ℝ) : (1:M2) + corner s = bank (1+s) := by
  ext i j
  all_goals fin_cases i <;> fin_cases j <;> simp [corner,bank]

end CVQKD.Discrete


