-- Prove2me | Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
-- name    : CVQKD_Heterodyne_Covariance
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:44.771044+00:00
-- url     : https://prove2.me/theorems/0caa82ba-ebb9-595e-888a-068ef4ff5137
-- title:
--   CVQKD definitions for Heterodyne / Covariance
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Heterodyne.Covariance` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Actual ordinary-coherent covariance for the physical passive action. Both honest records transform by U because the second recorded amplitude is complex conjugated before forming the optical ket. Specifically, it provides `recordAmplitude`, `recordAmplitude_norm_sq`, `recordAmplitude_one`, `recordAmplitude_zero`, `unitaryAmplitude_recordAmplitude` (5 declarations in total).
--
--   Mathematically, these definitions belong to the continuous heterodyne measurement operators, Gaussian kernels, and moment identities layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Heterodyne.Covariance` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/Covariance.lean#L48-L70

import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Actual ordinary-coherent covariance for the physical passive action.
Both honest records transform by U because the second recorded amplitude is
complex conjugated before forming the optical ket. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open Matrix MvPolynomial
namespace CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Invariant CVQKD.Purification CVQKD.VirtualSymmetry

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Optical AB amplitudes corresponding to the honest records X=x and Y=conj(beta). -/
def recordAmplitude (n : ℕ) (x y : Outcome n) : Amplitudes (ABModes n) :=
  WithLp.toLp 2 (fun ri => if ri.2 = 0 then x ri.1 else conj (y ri.1))

@[simp] theorem recordAmplitude_zero (n : ℕ) (x y : Outcome n) (r : Fin n) :
    recordAmplitude n x y (r, 0) = x r := by simp [recordAmplitude]

@[simp] theorem recordAmplitude_one (n : ℕ) (x y : Outcome n) (r : Fin n) :
    recordAmplitude n x y (r, 1) = conj (y r) := by simp [recordAmplitude]

theorem recordAmplitude_norm_sq (n : ℕ) (x y : Outcome n) :
    ‖recordAmplitude n x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two,
    recordAmplitude_zero, recordAmplitude_one, Complex.norm_conj, Finset.sum_add_distrib]

theorem unitaryAmplitude_recordAmplitude (n : ℕ) (U : ModeUnitary n) (x y : Outcome n) :
    unitaryAmplitude (ABModes n) (abUnitary n U) (recordAmplitude n x y) =
      recordAmplitude n (outcomeAction n U x) (outcomeAction n U y) := by
  ext ⟨r,i⟩
  fin_cases i <;>
    simp [unitaryAmplitude_apply, abUnitary, abMatrix, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, recordAmplitude,
      outcomeAction_apply, map_sum, map_mul]

end CVQKD.Heterodyne


