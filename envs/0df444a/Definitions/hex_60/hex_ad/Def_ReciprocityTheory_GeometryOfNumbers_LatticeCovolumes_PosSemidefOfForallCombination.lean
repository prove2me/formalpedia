-- Prove2me | Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
-- name    : ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:20:54.147062+00:00
-- url     : https://prove2.me/theorems/60ad27ee-07be-4110-9b86-d5b7e81ce705
-- title:
--   Pos Semidef Of Forall Combination
-- statement:
--   Definitions and structural lemmas for Pos Semidef Of Forall Combination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/PosSemidefOfForallCombination.lean

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_57.hex_d9.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_HadStA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module
open scoped ComplexOrder
variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {V' : Type*} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
end ReciprocityTheory.GeometryOfNumbersTheory


