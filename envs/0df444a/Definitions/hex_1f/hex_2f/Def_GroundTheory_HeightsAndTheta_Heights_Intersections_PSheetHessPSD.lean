-- Prove2me | Definitions.hex_1f.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSheetHessPSD
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_PSheetHessPSD
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:33:10.475192+00:00
-- url     : https://prove2.me/theorems/1f2f3d28-8920-46e9-b31e-66a343fbb451
-- title:
--   PSheet Hess PSD
-- statement:
--   Definitions and structural lemmas for PSheet Hess PSD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PSheetHessPSD.lean

import Mathlib
import Definitions.hex_fd.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StSheetHessPSD
import Definitions.hex_b3.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemiPosTwist
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped ComplexOrder
end GroundTheory.Heights₂.Heights.Inter


