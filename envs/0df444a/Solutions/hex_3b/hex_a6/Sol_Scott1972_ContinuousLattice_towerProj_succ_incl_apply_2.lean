-- Prove2me | solution 2 for Scott1972.ContinuousLattice.towerProj_succ_incl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:15.35749+00:00
-- url     : https://prove2.me/submissions/12c742fc-f9f2-49e9-b512-3e9585ee832d

import Definitions.hex_7d.hex_fa.Def_Scott1972_ContinuousLattice_InverseLimits
import Mathlib.Order.Hom.Basic
import Mathlib.Topology.Homeomorph.Defs
import Definitions.hex_97.hex_12.Def_Scott1972_ContinuousLattice_FunctionSpaceTower
set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
universe u
attribute [instance] CLat.str
variable (D₀ : CLat.{u})
  (j₀ : IsContinuousLatticeProjection D₀.carrier (ScottMap D₀.carrier D₀.carrier))
theorem solution (n : ℕ) (x : towerType D₀ (n + 1)) (y : towerType D₀ (n + 1)) :
    ((towerProj D₀ j₀ (n + 1)).incl x) y
      = (towerProj D₀ j₀ n).incl (x ((towerProj D₀ j₀ n).retr y)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
