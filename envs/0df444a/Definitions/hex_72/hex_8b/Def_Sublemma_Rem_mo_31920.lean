-- Prove2me | Definitions.hex_72.hex_8b.Def_Sublemma_Rem_mo_31920
-- name    : Sublemma_Rem_mo_31920
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:04.289599+00:00
-- url     : https://prove2.me/theorems/728bfbe3-ba22-566a-8ce5-090bbdfa3bf9
-- title:
--   Helpers for mo:31920
-- statement:
--   Lean definitions for Constant geodesic curvature of latitudes on the round sphere.
--
--   Source: https://mathoverflow.net/questions/31920
-- source:
--   https://mathoverflow.net/questions/31920

import Mathlib

set_option autoImplicit false

namespace Problem

abbrev Vec := Fin 3 → ℝ

noncomputable def latitude (r h t : ℝ) : Vec := ![r*Real.cos t, r*Real.sin t, h]

noncomputable def sqNorm (v : Vec) : ℝ := (v 0)^2+(v 1)^2+(v 2)^2

noncomputable def tangentAcceleration (r h t : ℝ) : Vec :=
  fun i => deriv (fun s => deriv (fun u => latitude r h u i) s) t + r^2 * latitude r h t i

end Problem


