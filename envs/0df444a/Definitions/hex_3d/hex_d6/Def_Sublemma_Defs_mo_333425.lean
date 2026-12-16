-- Prove2me | Definitions.hex_3d.hex_d6.Def_Sublemma_Defs_mo_333425
-- name    : Sublemma_Defs_mo_333425
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:19.15948+00:00
-- url     : https://prove2.me/theorems/3dd68722-33e6-59ee-9631-7912dc411fc3
-- title:
--   Definitions for A torus flow with a periodic first coordinate
-- statement:
--   Supporting definitions for A torus flow with a periodic first coordinate.
-- source:
--   https://mathoverflow.net/questions/333425

import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.Defs.mo_333425
abbrev AngleCircle := AddCircle (1 : ℝ)

noncomputable def flow (t : ℝ) (p : AngleCircle × AngleCircle) : AngleCircle × AngleCircle :=
  (p.1+(t:AngleCircle), p.2+((Real.sqrt 2*t:ℝ):AngleCircle))
end Sublemma.Defs.mo_333425


