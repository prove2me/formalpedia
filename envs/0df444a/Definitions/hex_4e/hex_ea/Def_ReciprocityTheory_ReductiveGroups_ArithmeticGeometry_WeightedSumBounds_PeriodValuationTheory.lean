-- Prove2me | Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T17:12:32.068785+00:00
-- url     : https://prove2.me/theorems/4eea4f07-c033-4251-bdc3-1bea9c8acab3
-- title:
--   Period Valuation Theory
-- statement:
--   Definitions and structural lemmas for Period Valuation Theory, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/WeightedSumBounds/PeriodValuationTheory.lean

import Mathlib
import Definitions.hex_ba.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TypicalCurveStructureConstants
import Definitions.hex_98.hex_d2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_RootStatement
import Definitions.hex_07.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_FactorialWeightedSumBound
import Definitions.hex_05.hex_51.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_OmBStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.Sh
def TypicalCurveTheory : Prop :=
  CoprimeMultiplicationBijective ∧ TypicalCurveEigenspace ∧ TypicalCurveBasisExists ∧ TypicalCurveTangentBasis ∧ TypicalCurveStructureConstants ∧ TypicalCurveValuationBounds ∧
    TypicalCurveRebasing ∧ RootStatement ∧ LowAStatement ∧ LowBStatement ∧ FactorialWeightedSumBound ∧
    FactorialMultiindexBound ∧ RadiusExponentInequality
def PeriodValuationTheory : Prop := OmStatement
end ReciprocityTheory.ChartRestriction.G.Sh


