-- Prove2me | Definitions.hex_94.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedSpaceClosedFibreFinitelyGeneratedExt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedSpaceClosedFibreFinitelyGeneratedExt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:08.95085+00:00
-- url     : https://prove2.me/theorems/948caed3-0dd4-5aba-9a96-6529dfa6fc5e
-- title:
--   Connected Space Closed Fibre Finitely Generated Ext
-- statement:
--   Definitions and structural lemmas for Connected Space Closed Fibre Finitely Generated Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectedSpaceClosedFibreFinitelyGeneratedExt.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_e0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomain
import Definitions.hex_8c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppBijectiveOfFlatBaseChangeGlobalFunctions
import Definitions.hex_c7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZariskiConnectednessIsPreconnectedFibreStatement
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


