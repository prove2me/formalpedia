-- Prove2me | Definitions.hex_d4.hex_00.Def_Probe_ZetaConjImport
-- name    : Probe_ZetaConjImport
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-06T10:03:06.789823+00:00
-- url     : https://prove2.me/theorems/d4008da6-cf9e-522d-b2f8-f026effcb199
-- title:
--   probe
-- statement:
--   probe
-- source:
--   probe

import Mathlib
import Theorems.hex_8f.hex_73.Thm_ZetaZeroLocalization_completedRiemannZeta0_conj

open Complex ComplexConjugate

example (s : ℂ) : completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by
  exact ZetaZeroLocalization.completedRiemannZeta0_conj s


