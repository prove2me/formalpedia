-- Prove2me | Definitions.hex_33.hex_6d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandD
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandD
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T17:07:09.537589+00:00
-- url     : https://prove2.me/theorems/336def5b-7a85-479d-b9fc-0d341690fbc7
-- title:
--   Units Herbrand D
-- statement:
--   Definitions and structural lemmas for Units Herbrand D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnitsHerbrandD.lean

import Mathlib
import Definitions.hex_bc.hex_75.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt
open Finset
variable {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] [NormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]
theorem rad_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) : 0 ≤ ρ * (1 / 2 : ℝ) ^ n := by positivity
end ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt


