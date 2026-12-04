-- Prove2me | Definitions.hex_d7.hex_40.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_PairBoundsBalanceCondition
-- name    : Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_PairBoundsBalanceCondition
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T19:16:33.178914+00:00
-- url     : https://prove2.me/theorems/d7403c1a-c17a-5ed1-a9fa-c1c9d9ebe584
-- title:
--   Pair Bounds Balance Condition
-- statement:
--   Definitions and structural lemmas for Pair Bounds Balance Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/ExponentGridsProofs/PairBoundsBalanceCondition.lean

import Mathlib
import Definitions.hex_ee.hex_d8.Def_Formalism_LocalToGlobal_ExponentGrids_IntegerShiftClosedExponent
import Definitions.hex_af.hex_25.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_ArithmeticBoundCyclicTwo
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw conjPl PlOver)
open Formalism.L2.Indef (DefBase DefSide DefCols SPer IndefNum IndefCore)
open Formalism.L2.GlobalTheoryTheory (Arith.Cst Arith.Lev Arith.Lev.admitted Arith.sg Arith.elt Arith.eltBar Arith.pOf Arith.EatT)
noncomputable section
namespace Formalism.AtG
namespace UnitPeriodBounds
open PlacesLyingOver Formalism.DivisionValues.PlaceSumConjugation
variable {K : Type} [Field K] [NumberField K]
end UnitPeriodBounds
open PlacesLyingOver UnitPeriodBounds Formalism.DivisionValues.PlaceSumConjugation Formalism.DivisionValues.ValuationRepresentative
end Formalism.AtG


