-- Prove2me | Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProjectiveEmbeddingFactorsProper
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProjectiveEmbeddingFactorsProper
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:25:28.817292+00:00
-- url     : https://prove2.me/theorems/319e7e1f-6866-527f-9806-04ca2fa65c21
-- title:
--   Closed Fibre Projective Embedding Factors Proper
-- statement:
--   Definitions and structural lemmas for Closed Fibre Projective Embedding Factors Proper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreProjectiveEmbeddingFactorsProper.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_47.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteOpenImmersionNbhdIsolatedFibrePointsStatement
import Definitions.hex_d3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SteinFactorisationConnectedFibresStatement
import Definitions.hex_53.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNoetherianProjectiveSpaceAndPullbackProperStatement
import Definitions.hex_95.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreEmbeddingLiftSeparatedFiniteTypeQuasiStatement
import Definitions.hex_7c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftToProjectiveBaseInjectiveOverClosedFibreStatement
import Definitions.hex_d9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictProperSectionsBijectiveToFibreOpenStatement
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SteinFibreClosedFibrePointSubsetOpenPartStatement
import Definitions.hex_e9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftGeometricPointOverClosedFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


