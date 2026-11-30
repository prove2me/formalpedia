-- Prove2me | Definitions.hex_1e.hex_ed.Def_NRR_PrimeModel_PhaseInterfaces
-- name    : NRR_PrimeModel_PhaseInterfaces
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:04:26.488403+00:00
-- url     : https://prove2.me/theorems/1eed637a-580a-59aa-8147-81b5e9f2007b
-- title:
--   Phase Interfaces
-- statement:
--   Definitions and structural lemmas for Phase Interfaces, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PhaseInterfaces.lean

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Definitions.hex_ae.hex_dd.Def_NRR_BodySpace
import Definitions.hex_67.hex_2b.Def_NRR_EMP_VariableBody
import Definitions.hex_ab.hex_ab.Def_NRR_Multivalued
import Definitions.hex_fc.hex_20.Def_NRR_TestMap_EquivarianceCore
set_option autoImplicit true
namespace NRR
namespace PrimeModel
abbrev SiteFamily := EMP.VariableBody.SiteFamily
end PrimeModel
end NRR


