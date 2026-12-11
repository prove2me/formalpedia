-- Prove2me | Definitions.hex_b3.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueLocalDescentsNearClosedFibreGalois
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueLocalDescentsNearClosedFibreGalois
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:33:07.435697+00:00
-- url     : https://prove2.me/theorems/b30a5d8a-917b-564a-93c2-4f7ba932284b
-- title:
--   Glue Local Descents Near Closed Fibre Galois
-- statement:
--   Definitions and structural lemmas for Glue Local Descents Near Closed Fibre Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueLocalDescentsNearClosedFibreGalois.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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
noncomputable section
namespace GlobalTheory.Mum.GlueNear
end GlobalTheory.Mum.GlueNear


