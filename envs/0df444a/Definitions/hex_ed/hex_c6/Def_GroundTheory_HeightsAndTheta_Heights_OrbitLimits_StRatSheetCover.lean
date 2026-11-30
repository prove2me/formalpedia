-- Prove2me | Definitions.hex_ed.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatSheetCover
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatSheetCover
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:27:26.315136+00:00
-- url     : https://prove2.me/theorems/edc6954a-7edb-5633-b323-6f51f5b9a53e
-- title:
--   St Rat Sheet Cover
-- statement:
--   Definitions and structural lemmas for St Rat Sheet Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StRatSheetCover.lean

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
def RatSheetCover.Statement : Prop :=
  ∀ (n d : ℕ) (J : Ideal (MvPolynomial (Fin n) ℂ)) (p : Fin d → MvPolynomial (Fin n) ℂ)
    (q : MvPolynomial (Fin n) ℂ),
    J.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = d →
      ∀ᵐ (y : Fin d → ℂ), ∀ x ∈ RatChart.ratFibre J p q y, ∃ s, RatChart.IsRatSheetAt J p q x s
end GroundTheory.Heights₂.Heights


