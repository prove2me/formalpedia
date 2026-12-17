-- Prove2me | Definitions.hex_67.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedOfFunctor
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedOfFunctor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:41:27.296567+00:00
-- url     : https://prove2.me/theorems/6739c0bd-eab6-590b-b568-c0fec9ff8ee7
-- title:
--   Closed Of Functor
-- statement:
--   Definitions and structural lemmas for Closed Of Functor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedOfFunctor.lean

import Mathlib
import Definitions.hex_aa.hex_13.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_LeftZeroDuality_H1StructureDimLe
import Definitions.hex_7c.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPowMulOfAway
import Definitions.hex_20.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalPropertyAffineIdealCriterionStatement
import Definitions.hex_80.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineIdealLocusCriterionStatement
import Definitions.hex_b2.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrivialLocusLocalToGlobalStatement
import Definitions.hex_c8.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperIntegralPerfectFamilyExistsStatement
import Definitions.hex_1e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricallyIntegralGlobalFunctionsConstantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual PositivityTheory.ObstructionTrivialLocus GlobalTheory.CompanionTheory.TrivLoc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.TrivLoc
end GlobalTheory.CompanionTheory.TrivLoc


