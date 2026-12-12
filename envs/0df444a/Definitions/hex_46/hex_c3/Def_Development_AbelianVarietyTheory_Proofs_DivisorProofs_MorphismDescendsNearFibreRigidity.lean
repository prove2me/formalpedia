-- Prove2me | Definitions.hex_46.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismDescendsNearFibreRigidity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismDescendsNearFibreRigidity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T08:57:08.94448+00:00
-- url     : https://prove2.me/theorems/46c3b320-ff24-5619-a597-f5f6623dd94e
-- title:
--   Morphism Descends Near Fibre Rigidity
-- statement:
--   Definitions and structural lemmas for Morphism Descends Near Fibre Rigidity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MorphismDescendsNearFibreRigidity.lean

import Mathlib
import Definitions.hex_a3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppBijectiveOfFlatBaseChangeGlobalFunctionsStatement
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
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
namespace GlobalTheory.MorDesc
end GlobalTheory.MorDesc


