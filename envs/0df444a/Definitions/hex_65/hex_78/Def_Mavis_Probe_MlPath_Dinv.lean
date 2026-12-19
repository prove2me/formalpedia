-- Prove2me | Definitions.hex_65.hex_78.Def_Mavis_Probe_MlPath_Dinv
-- name    : Mavis_Probe_MlPath_Dinv
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T20:13:26.103189+00:00
-- url     : https://prove2.me/theorems/6578e32a-c2a7-554e-b406-d0463bb59925
-- title:
--   Mathlib path resolution probe: Mathlib.Analysis.Calculus.Deriv.Inverse
-- statement:
--   Diagnostic probe card. The header imports exactly one Mathlib module path. If the path resolves, this trivial card compiles and publishes; if it does not resolve, the whole import block collapses and the innocent identifier True in the body is reported as unknown. Body: a single trivial theorem.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Mathlib.Analysis.Calculus.Deriv.Inverse


namespace Mavis
/-- Probe: does this Mathlib path resolve on the platform? -/
theorem mlPathDinv : True := trivial
end Mavis


