-- Prove2me | Definitions.hex_bb.hex_29.Def_Probe_DigammaAddOne
-- name    : Probe_DigammaAddOne
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-06T11:13:53.040245+00:00
-- url     : https://prove2.me/theorems/bb29dba2-6657-5585-9ead-1439ef836216
-- title:
--   probe
-- statement:
--   probe
-- source:
--   probe

import Mathlib
open Complex
theorem Probe_DigammaAddOne (s : ℂ) (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    digamma (s + 1) = digamma s + s⁻¹ := by
  exact digamma_apply_add_one s hs


