-- Prove2me | Definitions.hex_df.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordinateIndependent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordinateIndependent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:16.813659+00:00
-- url     : https://prove2.me/theorems/df670268-f646-53a3-9db6-1b476a21dcc4
-- title:
--   Closed Fibre Product Coordinate Independent
-- statement:
--   Definitions and structural lemmas for Closed Fibre Product Coordinate Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreProductCoordinateIndependent.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_9c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreEmbeddingMulImageEqOfFieldPointStatement
import Definitions.hex_79.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreFieldPointsInjectiveProjectiveMapStatement
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonFieldExtensionStatement
import Definitions.hex_45.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFieldExtCancelStatement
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


