-- Prove2me | Definitions.hex_62.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CechFlatComplexStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CechFlatComplexStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T10:06:18.284208+00:00
-- url     : https://prove2.me/theorems/626bc98e-845c-5145-bdda-e195d10917cd
-- title:
--   Cech Flat Complex Statement
-- statement:
--   Definitions and structural lemmas for Cech Flat Complex Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CechFlatComplexStatement.lean

import Mathlib
import Definitions.hex_32.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CechFlatComplex
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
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


