-- Prove2me | solution 2 for BKAR.Forest.mixedPartial_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:10.52153+00:00
-- url     : https://prove2.me/submissions/49052596-cfff-4f24-833b-c032a501b013

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Definitions.hex_a2.hex_5d.Def_BKAR_Interpolation
import Definitions.hex_e1.hex_e9.Def_BKAR_PartialDeriv
set_option autoImplicit false
open BKAR
variable {V : Type*} [DecidableEq V]
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (F : Forest V)
set_option maxHeartbeats 120000
theorem solution (ρ : (Edge V → ℝ) → ℝ) :
    F.mixedPartial ρ = mixedPartialList F.edges.toList ρ := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
