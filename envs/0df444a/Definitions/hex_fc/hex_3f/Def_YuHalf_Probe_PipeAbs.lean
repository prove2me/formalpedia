-- Prove2me | Definitions.hex_fc.hex_3f.Def_YuHalf_Probe_PipeAbs
-- name    : YuHalf_Probe_PipeAbs
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T22:29:45.189481+00:00
-- url     : https://prove2.me/theorems/fc3f0a5b-b017-5f10-9bc6-dbb85dee52fa
-- title:
--   Probe: is the pipe absolute-value notation available
-- statement:
--   Instrumentation card. Tests whether the absolute-value pipe notation is available with a minimal import set, so that a parse error in a campaign card can be attributed to the import context rather than to the card body.

import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

/-- Probe: is the absolute-value pipe notation `|x|` available in this environment,
and is it still available when `YuHalf.Headline` (and through it the whole R_old
chain) is imported? -/
theorem probe_pipe_abs (rho : ℝ) (h : |rho| ≤ 1) : |rho| ≤ 1 := h


