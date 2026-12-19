-- Prove2me | Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
-- name    : CVQKD_Discrete_CreationFactor
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:23.134483+00:00
-- url     : https://prove2.me/theorems/9172a306-6006-5962-b7d9-dcd0cf0cb2c3
-- title:
--   CVQKD definitions for Discrete / CreationFactor
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.CreationFactor` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Identification of the explicit finite factor with the matrix exponential of the truncated creation matrix, in the order used in the score bound. Specifically, it provides `creationMatrix`, `rootFac_succ` (2 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.CreationFactor` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/CreationFactor.lean#L12-L18

import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression

/-! Identification of the explicit finite factor with the matrix exponential
of the truncated creation matrix, in the order used in the score bound. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

def creationMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if i.val = j.val + 1 then (Real.sqrt (j.val + 1 : ℝ) : ℂ) else 0

theorem rootFac_succ (j : ℕ) : rootFac (j + 1) = Real.sqrt (j + 1 : ℝ) * rootFac j := by
  rw [rootFac, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.sqrt_mul (by positivity)]
  rfl

end CVQKD.Discrete


