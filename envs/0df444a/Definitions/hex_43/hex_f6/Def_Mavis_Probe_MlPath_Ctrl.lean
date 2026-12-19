-- Prove2me | Definitions.hex_43.hex_f6.Def_Mavis_Probe_MlPath_Ctrl
-- name    : Mavis_Probe_MlPath_Ctrl
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T20:13:25.911787+00:00
-- url     : https://prove2.me/theorems/43f62608-949c-5559-83b6-609adbbe6dec
-- title:
--   Mathlib path resolution probe: Mathlib.Analysis.Calculus.Deriv.Inv
-- statement:
--   Diagnostic probe card. The header imports exactly one Mathlib module path. If the path resolves, this trivial card compiles and publishes; if it does not resolve, the whole import block collapses and the innocent identifier True in the body is reported as unknown. Body: a single trivial theorem.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Mathlib.Analysis.Calculus.Deriv.Inv


namespace Mavis
/-- Probe: does this Mathlib path resolve on the platform? -/
theorem mlPathCtrl : True := trivial
end Mavis


