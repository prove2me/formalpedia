-- Prove2me | Definitions.hex_97.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulDescendsNearClosedFibreOfEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulDescendsNearClosedFibreOfEmbedding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:49:32.2745+00:00
-- url     : https://prove2.me/theorems/974b7240-5ef9-5287-b0fd-e7c80cc2f722
-- title:
--   Mul Descends Near Closed Fibre Of Embedding
-- statement:
--   Definitions and structural lemmas for Mul Descends Near Closed Fibre Of Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulDescendsNearClosedFibreOfEmbedding.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppTopBijectiveAndSurjectiveNormalDomainStatement
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismDescendsNearFibreRigidityStatement
import Definitions.hex_39.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenMulPointOnPullbackContainingClosedFibrStatement
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordConstantOnProjectionFibreStatement
import Definitions.hex_72.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismLocalDescentsGlueUnionStatement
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


