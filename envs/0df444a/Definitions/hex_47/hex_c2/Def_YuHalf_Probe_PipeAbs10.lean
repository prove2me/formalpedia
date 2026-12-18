-- Prove2me | Definitions.hex_47.hex_c2.Def_YuHalf_Probe_PipeAbs10
-- name    : YuHalf_Probe_PipeAbs10
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T22:35:04.625412+00:00
-- url     : https://prove2.me/theorems/47c2bbb8-d26d-5e41-820a-9dac920ba5ba
-- title:
--   notation bisect p10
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
import Theorems.hex_53.hex_6a.Thm_SymQStab_Half_regime4
set_option autoImplicit false

theorem probe_abs_ascii (rho : ℝ) (h : |rho| ≤ 1) : |rho| ≤ 1 := h

theorem probe_abs_greek (ρ : ℝ) (h : |ρ| ≤ 1) : |ρ| ≤ 1 := h


