-- Prove2me | Definitions.hex_62.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CocycleDefinesDescendedLineBundleStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CocycleDefinesDescendedLineBundleStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:53:14.418142+00:00
-- url     : https://prove2.me/theorems/626a0a6a-2bd8-5912-aaa1-5c64e55ccb1e
-- title:
--   Cocycle Defines Descended Line Bundle Statement
-- statement:
--   Definitions and structural lemmas for Cocycle Defines Descended Line Bundle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CocycleDefinesDescendedLineBundleStatement.lean

import Mathlib
import Definitions.hex_c1.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CocycleDefinesDescendedLineBundle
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


