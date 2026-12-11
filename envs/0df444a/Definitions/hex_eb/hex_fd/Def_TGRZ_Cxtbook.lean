-- Prove2me | Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
-- name    : TGRZ_Cxtbook
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T09:48:15.768946+00:00
-- url     : https://prove2.me/theorems/ebfdb27a-9eab-59e4-9817-d09e2413c5d2
-- title:
--   book functional $C_{x,t}$
-- statement:
--   Defines the book functional $C_{x,t}=\log\bigl(1+\log(4t)/(2\log(9T/(2.004t)))\bigr)$, the logarithm appearing inside the platform constant `Rbook`.

import Mathlib
namespace Helfgott

/-- The book functional `C_{x,t}` in the normalisation of [H] (cf. `Rbook`):
`log (1 + log (4t) / (2 log (9T/(2.004 t))))`. -/
noncomputable def Cxtbook (T t : ℝ) : ℝ :=
  Real.log (1 + Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t))))

end Helfgott


