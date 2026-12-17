-- Prove2me | Definitions.hex_56.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZariskiConnectednessIsPreconnectedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZariskiConnectednessIsPreconnectedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:02:34.856962+00:00
-- url     : https://prove2.me/theorems/563249d3-2653-5e06-9e06-b9b8e7a6a17c
-- title:
--   Zariski Connectedness Is Preconnected Fibre
-- statement:
--   Definitions and structural lemmas for Zariski Connectedness Is Preconnected Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZariskiConnectednessIsPreconnectedFibre.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_fd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreconnectedClosedFibreProperCompleteLocalNoetStatement
import Definitions.hex_a3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppBijectiveOfFlatBaseChangeGlobalFunctionsStatement
import Definitions.hex_8a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentOfClopen
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNoetherianRingAdicCompletionOfNoetherian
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
namespace GlobalTheory.ZConn
end GlobalTheory.ZConn


