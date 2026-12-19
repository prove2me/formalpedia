-- Prove2me | Definitions.hex_14.hex_6f.Def_CVQKD_Discrete_InverseColumns
-- name    : CVQKD_Discrete_InverseColumns
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:20.874249+00:00
-- url     : https://prove2.me/theorems/146f3d41-c69a-5a8d-956c-0c83a4a0aaa6
-- title:
--   CVQKD definitions for Discrete / InverseColumns
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.InverseColumns` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Explicit inversion on every number ket. No inverse on the whole Hilbert space is used. Each column is a finite sum of vectors with infinite tails. Specifically, it provides `factorEntry`, `inverseKet`, `inverseWeight` (3 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.InverseColumns` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/InverseColumns.lean#L33-L67

import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

/-! Explicit inversion on every number ket. No inverse on the whole Hilbert
space is used. Each column is a finite sum of vectors with infinite tails. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

def inverseWeight (d : ℝ) (w : ℂ) (g : ℝ) (j k : ℕ) : ℂ :=
  (Real.exp g : ℂ) * (d : ℂ) ^ (k + 1) * conj (raiseCoeff (-w) j k)

def inverseKet (d : ℝ) (w : ℂ) (g : ℝ) (j : ℕ) : Mode :=
  ∑ k ∈ Finset.range (j + 1), inverseWeight d w g j k • raisedKet (-w) k

/-- The factor on the right of the compressed inverse is lower triangular. -/
def factorEntry (d : ℝ) (w : ℂ) (i k : ℕ) : ℂ :=
  raiseCoeff (-w) i k * (Real.sqrt d : ℂ) ^ (k + 1)

end CVQKD.Discrete


