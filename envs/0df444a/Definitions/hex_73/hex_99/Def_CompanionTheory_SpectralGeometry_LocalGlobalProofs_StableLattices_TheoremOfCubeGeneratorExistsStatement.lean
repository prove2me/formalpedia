-- Prove2me | Definitions.hex_73.hex_99.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TheoremOfCubeGeneratorExistsStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TheoremOfCubeGeneratorExistsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T12:18:11.150909+00:00
-- url     : https://prove2.me/theorems/7399080c-b727-5184-9409-14520454767e
-- title:
--   Theorem Of Cube Generator Exists Statement
-- statement:
--   Definitions and structural lemmas for Theorem Of Cube Generator Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/TheoremOfCubeGeneratorExistsStatement.lean

import Mathlib
import Definitions.hex_f7.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TheoremOfCubeGeneratorExists
import Definitions.hex_b1.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LinearCombinationGeneratorSectionExistsStatement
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


