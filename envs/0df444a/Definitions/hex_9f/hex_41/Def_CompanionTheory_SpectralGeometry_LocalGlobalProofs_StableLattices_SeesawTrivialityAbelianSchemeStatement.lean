-- Prove2me | Definitions.hex_9f.hex_41.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SeesawTrivialityAbelianSchemeStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SeesawTrivialityAbelianSchemeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T17:37:37.914328+00:00
-- url     : https://prove2.me/theorems/9f411135-4187-5268-b820-c62a93456674
-- title:
--   Seesaw Triviality Abelian Scheme Statement
-- statement:
--   Definitions and structural lemmas for Seesaw Triviality Abelian Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SeesawTrivialityAbelianSchemeStatement.lean

import Mathlib
import Definitions.hex_a3.hex_da.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SeesawTrivialityAbelianScheme
import Definitions.hex_ee.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineBundleTrivialOfDescendedGeneratorStatement
import Definitions.hex_b1.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LinearCombinationGeneratorSectionExistsStatement
import Definitions.hex_4c.hex_d9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FlatCoverBaseChangeProductStatement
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


