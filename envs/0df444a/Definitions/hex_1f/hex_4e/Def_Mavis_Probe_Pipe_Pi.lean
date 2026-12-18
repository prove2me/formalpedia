-- Prove2me | Definitions.hex_1f.hex_4e.Def_Mavis_Probe_Pipe_Pi
-- name    : Mavis_Probe_Pipe_Pi
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T22:46:38.345589+00:00
-- url     : https://prove2.me/theorems/1f4ee87c-4e51-5747-aa91-6e2209f4366a
-- title:
--   Pipe-notation parse probe: Pi
-- statement:
--   Isolating probe for a notation-parsing failure.  The body uses the absolute-value pipe notation `|rho|` in binder-type position (inside a subtype `{{rho : Real // |rho| <= 1}}`), which is exactly the position that fails to parse with `unexpected token '|'` when a particular Mathlib import is present.  This probe imports `Mathlib.Analysis.Real.Sqrt` (which provides the `|x|` notation) plus, depending on the probe, one candidate offending module.  If it publishes, the candidate is innocent; if it fails with a parse error, the candidate is the offender.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi

/-- probe: does `|rho|` still parse in BINDER-TYPE position after this import? -/
def probePipe : {rho : Real // |rho| <= 1} -> Real := fun rho => rho.1


