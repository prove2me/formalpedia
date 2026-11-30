-- Prove2me | Definitions.hex_ba.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceWeightMassFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceWeightMassFinite
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:39:41.898142+00:00
-- url     : https://prove2.me/theorems/ba97abf6-f57d-5684-af2c-31d94389aa83
-- title:
--   St Slice Weight Mass Finite
-- statement:
--   Definitions and structural lemmas for St Slice Weight Mass Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StSliceWeightMassFinite.lean

import Mathlib
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
def SliceWeightMassFinite.Statement : Prop :=
  ∀ (n d : ℕ) (h : HermNorm n) (I : Ideal (MvPolynomial (Fin n) ℂ)) (ℓ : Fin n → ℂ)
    (A : Matrix (Fin d) (Fin n) ℂ) (a : (Fin n → ℂ) → ℝ),
    I.IsPrime → linForm ℓ - 1 ∈ I → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) = d →
    IsFiniteProjection I A →
    (∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → a (t • x) = a x) → ContinuousOn a {x | x ≠ 0} →
      Integrable (chartAbsDens I A a (fun _ x => Real.log (h.dualNorm x)))
end
end GroundTheory.Heights₂.Heights


