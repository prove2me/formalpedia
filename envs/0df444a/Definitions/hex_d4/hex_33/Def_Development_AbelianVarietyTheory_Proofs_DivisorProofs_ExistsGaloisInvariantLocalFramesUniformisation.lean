-- Prove2me | Definitions.hex_d4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisInvariantLocalFramesUniformisation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisInvariantLocalFramesUniformisation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T03:01:17.789076+00:00
-- url     : https://prove2.me/theorems/d4335e04-bea7-5d82-8040-5ddb3fb5fe7f
-- title:
--   Exists Galois Invariant Local Frames Uniformisation
-- statement:
--   Definitions and structural lemmas for Exists Galois Invariant Local Frames Uniformisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisInvariantLocalFramesUniformisation.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_98.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmEqMapGm
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedFrameNearClosedFibreStatement
import Definitions.hex_36.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedFrameOffClosedFibreStatement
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


