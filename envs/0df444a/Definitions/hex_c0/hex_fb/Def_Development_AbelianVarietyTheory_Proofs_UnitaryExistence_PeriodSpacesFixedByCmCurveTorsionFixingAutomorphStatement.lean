-- Prove2me | Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodSpacesFixedByCmCurveTorsionFixingAutomorphStatement
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodSpacesFixedByCmCurveTorsionFixingAutomorphStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T17:26:28.417003+00:00
-- url     : https://prove2.me/theorems/c0fbcdf0-247b-5aba-aeae-bc09b246914e
-- title:
--   Period Spaces Fixed By Cm Curve Torsion Fixing Automorph Statement
-- statement:
--   Definitions and structural lemmas for Period Spaces Fixed By Cm Curve Torsion Fixing Automorph Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/PeriodSpacesFixedByCmCurveTorsionFixingAutomorphStatement.lean

import Mathlib
import Definitions.hex_2f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodSpacesFixedByCmCurveTorsionFixingAutomorph
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj


