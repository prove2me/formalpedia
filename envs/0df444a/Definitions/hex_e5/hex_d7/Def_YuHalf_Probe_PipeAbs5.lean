-- Prove2me | Definitions.hex_e5.hex_d7.Def_YuHalf_Probe_PipeAbs5
-- name    : YuHalf_Probe_PipeAbs5
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T22:32:29.612775+00:00
-- url     : https://prove2.me/theorems/e5d7ce30-70bc-57a3-b5a1-fadc0b7aac3e
-- title:
--   notation probe probeP5
-- statement:
--   probe

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_1e.hex_7d.Def_YuQ9_E798
import Definitions.hex_5c.hex_0f.Def_YuQ9_E804
import Definitions.hex_58.hex_4f.Def_YuHalf_C2003
import Definitions.hex_9a.hex_20.Def_YuHalf_C2006
import Definitions.hex_29.hex_d5.Def_YuQ9_E805a
set_option autoImplicit false

/-- ASCII probe -/
theorem probe_abs_ascii (rho : ℝ) (h : |rho| ≤ 1) : |rho| ≤ 1 := h

/-- Greek probe -/
theorem probe_abs_greek (ρ : ℝ) (h : |ρ| ≤ 1) : |ρ| ≤ 1 := h


