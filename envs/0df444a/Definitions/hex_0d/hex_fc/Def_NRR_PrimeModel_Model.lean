-- Prove2me | Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
-- name    : NRR_PrimeModel_Model
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:11:26.362164+00:00
-- url     : https://prove2.me/theorems/0dfc7ce2-26d8-57bb-aa8f-0cd5a1d0ef5f
-- title:
--   Model
-- statement:
--   Definitions and structural lemmas for Model, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean

import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
import Theorems.hex_4a.hex_84.Thm_NRR_Config_continuous_smul

set_option autoImplicit true
namespace NRR
variable {p : ℕ}
structure PrimeConfigurationModel (hp : Nat.Prime p) where
  Point : Type
  [metricSpace : MetricSpace Point]
  [compactSpace : CompactSpace Point]
  [nonemptyPoint : Nonempty Point]
  [pointAction : MulAction (PrimeSymmetry hp) Point]
  continuous_smul :
    ∀ g : PrimeSymmetry hp, Continuous fun x : Point => g • x
  toConfig : C(Point, Config p)
  toConfig_equivariant : IsPrimeEquivariant (hp := hp) toConfig
  reference : C(Point, ZeroSum p)
  reference_equivariant : IsPrimeEquivariant (hp := hp) reference
namespace PrimeConfigurationModel
variable {hp : Nat.Prime p}
attribute [instance] PrimeConfigurationModel.metricSpace
  PrimeConfigurationModel.compactSpace
  PrimeConfigurationModel.nonemptyPoint
  PrimeConfigurationModel.pointAction
def referenceZeroSet (M : PrimeConfigurationModel hp) : Set M.Point :=
  {x | M.reference x = 0}
end PrimeConfigurationModel
end NRR


