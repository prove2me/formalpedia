-- Prove2me | Definitions.hex_69.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatFibreAvoid
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatFibreAvoid
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:26:49.528614+00:00
-- url     : https://prove2.me/theorems/6922a274-fa28-51a7-9d54-61f28bc3941e
-- title:
--   St Rat Fibre Avoid
-- statement:
--   Definitions and structural lemmas for St Rat Fibre Avoid, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StRatFibreAvoid.lean

import Mathlib
import Definitions.hex_04.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_RatChartObjects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory ComplexSets
def RatFibreAvoid.Statement : Prop :=
  ∀ (n d : ℕ) (J : Ideal (MvPolynomial (Fin n) ℂ)) (p : Fin d → MvPolynomial (Fin n) ℂ)
    (q f : MvPolynomial (Fin n) ℂ),
    J.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = d → f ∉ J →
      ∀ᵐ (y : Fin d → ℂ), ∀ x ∈ RatChart.ratFibre J p q y, eval x f ≠ 0
end GroundTheory.Heights₂.Heights


