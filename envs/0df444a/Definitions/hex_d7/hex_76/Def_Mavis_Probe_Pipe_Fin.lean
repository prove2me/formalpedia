-- Prove2me | Definitions.hex_d7.hex_76.Def_Mavis_Probe_Pipe_Fin
-- name    : Mavis_Probe_Pipe_Fin
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T22:46:33.036484+00:00
-- url     : https://prove2.me/theorems/d77619ed-1095-563c-9b88-9ebccfec9559
-- title:
--   Pipe-notation parse probe: Fin
-- statement:
--   Isolating probe for a notation-parsing failure.  The body uses the absolute-value pipe notation `|rho|` in binder-type position (inside a subtype `{{rho : Real // |rho| <= 1}}`), which is exactly the position that fails to parse with `unexpected token '|'` when a particular Mathlib import is present.  This probe imports `Mathlib.Analysis.Real.Sqrt` (which provides the `|x|` notation) plus, depending on the probe, one candidate offending module.  If it publishes, the candidate is innocent; if it fails with a parse error, the candidate is the offender.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Fin

/-- probe: does `|rho|` still parse in BINDER-TYPE position after this import? -/
def probePipe : {rho : Real // |rho| <= 1} -> Real := fun rho => rho.1


