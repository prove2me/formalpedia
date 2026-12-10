-- Prove2me | Definitions.hex_ee.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineBundleTrivialOfDescendedGeneratorStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineBundleTrivialOfDescendedGeneratorStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T12:57:47.26249+00:00
-- url     : https://prove2.me/theorems/ee6d8f13-6ab1-574d-9556-1ba1351e9b9e
-- title:
--   Line Bundle Trivial Of Descended Generator Statement
-- statement:
--   Definitions and structural lemmas for Line Bundle Trivial Of Descended Generator Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LineBundleTrivialOfDescendedGeneratorStatement.lean

import Mathlib
import Definitions.hex_95.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineBundleTrivialOfDescendedGenerator
import Definitions.hex_41.hex_84.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FlatDescentOfUnitsStatement
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
attribute [local instance] Over.cartesianMonoidalCategory


