-- Prove2me | Definitions.hex_e5.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeJacMeasurable
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeJacMeasurable
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:58:56.20824+00:00
-- url     : https://prove2.me/theorems/e5ff592e-b8c7-4f19-9640-15a72fd67ec8
-- title:
--   Statements Cone Jac Measurable
-- statement:
--   Definitions and structural lemmas for Statements Cone Jac Measurable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsConeJacMeasurable.lean

import Mathlib
import Definitions.hex_8e.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeTangentAverage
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
open MvPolynomial MeasureTheory Module
open scoped ENNReal
noncomputable section
def ConeJacMeasurable.Statement : Prop :=
  ∀ (n m : ℕ) (h : HermNorm n) (J : Ideal (MvPolynomial (Fin n) ℂ)), IsProjPrime J → 0 < m → m ≤ n →
    (∀ᵐ π : Fin m → Fin n → ℂ, ∀ᵐ w : EuclideanSpace ℂ (Fin m), fibreCount h J π w ≠ ⊤) →
      AEMeasurable (fun p : (Fin m → Fin n → ℂ) × EuclideanSpace ℂ (Fin n) => coneJac h J p.1 p.2)
        ((volume : Measure (Fin m → Fin n → ℂ)).prod
          ((Measure.hausdorffMeasure ((2 * m : ℕ) : ℝ)).restrict (coneSet h J)))
end
end GroundTheory.Heights₂.Heights


