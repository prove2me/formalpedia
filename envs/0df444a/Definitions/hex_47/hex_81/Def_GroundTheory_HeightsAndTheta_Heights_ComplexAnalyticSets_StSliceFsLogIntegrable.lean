-- Prove2me | Definitions.hex_47.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFsLogIntegrable
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFsLogIntegrable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:57:10.305226+00:00
-- url     : https://prove2.me/theorems/478116eb-d216-52ae-ba5b-46229b875297
-- title:
--   St Slice Fs Log Integrable
-- statement:
--   Definitions and structural lemmas for St Slice Fs Log Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StSliceFsLogIntegrable.lean

import Mathlib
import Definitions.hex_25.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLogIntegrable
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
def SliceFsLogIntegrable.Statement : Prop :=
  ∀ (n e : ℕ) (h : HermNorm n) (J : Ideal (MvPolynomial (Fin n) ℂ))
    (F : MvPolynomial (Fin (e + 2) × Fin n) ℂ) (u ℓ : Fin n → ℂ) (A : Matrix (Fin (e + 1)) (Fin n) ℂ),
    IsProjPrime J → IsChowForm J (e + 2) F → linForm u ∉ J → linForm ℓ ∉ J →
    IsFiniteProjection (J ⊔ Ideal.span {linForm ℓ - 1}) A →
      Integrable (chartAbsDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (fsLog h u)
        (fun _ x => Real.log (h.dualNorm x)))
end
end GroundTheory.Heights₂.Heights


