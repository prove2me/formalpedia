-- Prove2me | Definitions.hex_61.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsClosedPointChartField
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsClosedPointChartField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:07:24.543843+00:00
-- url     : https://prove2.me/theorems/61832ea5-605b-4569-b8b9-26aba82cc9c5
-- title:
--   Statements Closed Point Chart Field
-- statement:
--   Definitions and structural lemmas for Statements Closed Point Chart Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsClosedPointChartField.lean

import Mathlib
import Definitions.hex_67.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeClosedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
namespace ObjectsChow
open MvPolynomial
def ClosedPointChartField.Statement : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) F)) (i : Fin n),
    IsProjPrime I → ringKrullDim (MvPolynomial (Fin n) F ⧸ I) = ((1 : ℕ) : WithBot ℕ∞) → X i ∉ I →
      IsField (MvPolynomial (Fin n) F ⧸ (I ⊔ Ideal.span {X i - 1})) ∧
        Module.Finite F (MvPolynomial (Fin n) F ⧸ (I ⊔ Ideal.span {X i - 1}))
end ObjectsChow
end GroundTheory.Heights₂.Heights


