-- Prove2me | Definitions.hex_c8.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperIntegralPerfectFamilyExistsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperIntegralPerfectFamilyExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:14:26.599375+00:00
-- url     : https://prove2.me/theorems/c84a5c8f-1f54-552d-9461-10ab45151c6b
-- title:
--   Proper Integral Perfect Family Exists Statement
-- statement:
--   Definitions and structural lemmas for Proper Integral Perfect Family Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperIntegralPerfectFamilyExistsStatement.lean

import Mathlib
import Definitions.hex_3f.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperIntegralPerfectFamilyExists
import Mathlib
import Definitions.hex_aa.hex_13.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_LeftZeroDuality_H1StructureDimLe
import Definitions.hex_7c.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPowMulOfAway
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual PositivityTheory.ObstructionTrivialLocus GlobalTheory.CompanionTheory.TrivLoc
attribute [local instance] Over.cartesianMonoidalCategory


