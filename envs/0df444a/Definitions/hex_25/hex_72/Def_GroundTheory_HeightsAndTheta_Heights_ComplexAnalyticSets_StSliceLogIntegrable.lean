-- Prove2me | Definitions.hex_25.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLogIntegrable
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLogIntegrable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:42:31.805928+00:00
-- url     : https://prove2.me/theorems/2572a3b2-5445-5dcc-b60a-a7f169145b13
-- title:
--   St Slice Log Integrable
-- statement:
--   Definitions and structural lemmas for St Slice Log Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StSliceLogIntegrable.lean

import Mathlib
import Definitions.hex_e7.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsCurrent
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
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
open MvPolynomial MeasureTheory Matrix ComplexSets
noncomputable section
def SliceLogIntegrable.Statement : Prop :=
  ∀ (n e : ℕ) (h : HermNorm n) (J : Ideal (MvPolynomial (Fin n) ℂ))
    (F : MvPolynomial (Fin (e + 2) × Fin n) ℂ) (u ℓ : Fin n → ℂ) (A : Matrix (Fin (e + 1)) (Fin n) ℂ),
    IsProjPrime J → IsChowForm J (e + 2) F → linForm u ∉ J → linForm ℓ ∉ J →
    IsFiniteProjection (J ⊔ Ideal.span {linForm ℓ - 1}) A →
      Integrable (chartAbsDens (J ⊔ Ideal.span {linForm ℓ - 1}) A
        (fun x => Real.log (h.dualNorm x) - Real.log ‖linEval u x‖)
        (fun _ x => Real.log (h.dualNorm x)))
end
end GroundTheory.Heights₂.Heights


