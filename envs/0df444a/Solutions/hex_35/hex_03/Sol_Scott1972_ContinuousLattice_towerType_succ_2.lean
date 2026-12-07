-- Prove2me | solution 2 for Scott1972.ContinuousLattice.towerType_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:51:46.740489+00:00
-- url     : https://prove2.me/submissions/f5e9126d-3553-4826-b7c6-e24f5a4330a4

import Definitions.hex_7d.hex_fa.Def_Scott1972_ContinuousLattice_InverseLimits
import Mathlib.Order.Hom.Basic
import Mathlib.Topology.Homeomorph.Defs
import Definitions.hex_97.hex_12.Def_Scott1972_ContinuousLattice_FunctionSpaceTower
set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
universe u
attribute [instance] CLat.str
theorem solution (D₀ : CLat.{u}) (n : ℕ) :
    towerType D₀ (n + 1) = ScottMap (towerType D₀ n) (towerType D₀ n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
