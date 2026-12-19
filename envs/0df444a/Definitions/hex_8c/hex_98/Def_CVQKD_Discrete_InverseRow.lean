-- Prove2me | Definitions.hex_8c.hex_98.Def_CVQKD_Discrete_InverseRow
-- name    : CVQKD_Discrete_InverseRow
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:50.56026+00:00
-- url     : https://prove2.me/theorems/8c98062d-56ee-586b-86ca-df1edd629b63
-- title:
--   CVQKD definitions for Discrete / InverseRow
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.InverseRow` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Division of the number row by the positive square root on its dense range. The extension is an explicit continuous linear map. Specifically, it provides `dividedRow`, `inverseRow`, `tiltRoot` (3 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.InverseRow` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/InverseRow.lean#L15-L66

import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis

/-! Division of the number row by the positive square root on its dense
range. The extension is an explicit continuous linear map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

open ContinuousLinearMap CVQKD.TraceClass

def tiltRoot (d : ℝ) (w : ℂ) (g : ℝ) : Mode →L[ℂ] Mode :=
  CFC.sqrt (tiltEffect d w g)

def inverseRow (m : ℕ) (d : ℝ) (w : ℂ) (g : ℝ) : Mode →L[ℂ] Levels m :=
  adjoint ((tiltRoot d w g).comp (inverseLift m d w g))

section Output

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {m : ℕ}

/-- The real scalar cancels the scalar in the compressed inverse. The label
map B may include the complex phase of the analytic score factor. -/
def dividedRow (d : ℝ) (w : ℂ) (g : ℝ) (B : Levels m →L[ℂ] E) : Mode →L[ℂ] E :=
  (Real.exp (-g / 2) : ℂ) • B.comp (inverseRow m d w g)

end Output
end CVQKD.Discrete


