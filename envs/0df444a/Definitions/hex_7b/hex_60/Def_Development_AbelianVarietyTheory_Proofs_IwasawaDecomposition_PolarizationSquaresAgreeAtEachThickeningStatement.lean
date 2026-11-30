-- Prove2me | Definitions.hex_7b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationSquaresAgreeAtEachThickeningStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationSquaresAgreeAtEachThickeningStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:48:55.176314+00:00
-- url     : https://prove2.me/theorems/7b608141-2290-4bfc-a976-9f7052a09438
-- title:
--   Polarization Squares Agree At Each Thickening Statement
-- statement:
--   Definitions and structural lemmas for Polarization Squares Agree At Each Thickening Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationSquaresAgreeAtEachThickeningStatement.lean

import Mathlib
import Definitions.hex_e4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationSquaresAgreeAtEachThickening
import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


