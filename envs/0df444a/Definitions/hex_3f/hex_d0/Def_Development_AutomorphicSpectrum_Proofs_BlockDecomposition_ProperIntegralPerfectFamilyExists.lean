-- Prove2me | Definitions.hex_3f.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperIntegralPerfectFamilyExists
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperIntegralPerfectFamilyExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:54:32.168487+00:00
-- url     : https://prove2.me/theorems/3fd05bf3-05a8-5492-9cba-bde62c3dd684
-- title:
--   Proper Integral Perfect Family Exists
-- statement:
--   Definitions and structural lemmas for Proper Integral Perfect Family Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperIntegralPerfectFamilyExists.lean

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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.TrivLoc
end GlobalTheory.CompanionTheory.TrivLoc


