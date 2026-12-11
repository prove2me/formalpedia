-- Prove2me | Definitions.hex_b8.hex_52.Def_P1_03_theta
-- name    : P1_03_theta
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-11T00:36:18.933509+00:00
-- url     : https://prove2.me/theorems/b852c1b4-0c78-5af2-a4cb-2abaa5b7fada
-- title:
--   theta

import Mathlib
import Definitions.hex_3a.hex_17.Def_P1_03_vnorm2
import Definitions.hex_d4.hex_8e.Def_P1_03_hip

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- Definition 2.7: angle between the lines `⟨x⟩` and `⟨y⟩` (for nonzero `x`, `y`). -/
noncomputable def theta (x y : Fin 2 → ℂ) : ℝ :=
  Real.arccos (‖hip x y‖ / (vnorm2 x * vnorm2 y))
end P103


