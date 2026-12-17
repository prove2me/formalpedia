-- Prove2me | Definitions.hex_d7.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrivialLocusLocalToGlobal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrivialLocusLocalToGlobal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:38:31.341793+00:00
-- url     : https://prove2.me/theorems/d7f0aaaf-40ed-5580-bd9d-9c96adfe3594
-- title:
--   Trivial Locus Local To Global
-- statement:
--   Definitions and structural lemmas for Trivial Locus Local To Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TrivialLocusLocalToGlobal.lean

import Mathlib
import Definitions.hex_aa.hex_13.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_LeftZeroDuality_H1StructureDimLe
import Definitions.hex_7c.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPowMulOfAway
import Definitions.hex_e9.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsIsoAppOfIsAbelianScheme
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


