-- Prove2me | Definitions.hex_d4.hex_39.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OperatorExistsOfUnitaryContinuous
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OperatorExistsOfUnitaryContinuous
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:05:56.20013+00:00
-- url     : https://prove2.me/theorems/d439fad5-f67c-55e0-b26e-ff0a2a92b0ba
-- title:
--   Operator Exists Of Unitary Continuous
-- statement:
--   Definitions and structural lemmas for Operator Exists Of Unitary Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OperatorExistsOfUnitaryContinuous.lean

import Definitions.hex_1d.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LeftTranslateSet
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Definitions.hex_f3.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjDensUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
def StepsB' (n₀ : ℕ) (A C : ℝ) : Prop :=
  ∀ X : CData, X.HypB n₀ A → X.GapAboveThreeHalvesPower → X.GapAboveSquareRootThreshold C → RepA X ∧ UnimodF X ∧ X.CuspStep
end Formalism.MainNotions.LeviCoordinates
end


