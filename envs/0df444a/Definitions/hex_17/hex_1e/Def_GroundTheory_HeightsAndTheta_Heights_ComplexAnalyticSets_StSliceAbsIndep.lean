-- Prove2me | Definitions.hex_17.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceAbsIndep
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceAbsIndep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:01.978108+00:00
-- url     : https://prove2.me/theorems/171e3654-2db5-5f97-884c-c5190b2a9f6d
-- title:
--   St Slice Abs Indep
-- statement:
--   Definitions and structural lemmas for St Slice Abs Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StSliceAbsIndep.lean

import Mathlib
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
def SliceAbsIndep.Statement : Prop :=
  ∀ (n e : ℕ) (h : HermNorm n) (J : Ideal (MvPolynomial (Fin n) ℂ))
    (F : MvPolynomial (Fin (e + 2) × Fin n) ℂ) (ℓ ℓ' : Fin n → ℂ)
    (A A' : Matrix (Fin (e + 1)) (Fin n) ℂ) (w : (Fin n → ℂ) → ℝ),
    IsProjPrime J → IsChowForm J (e + 2) F → linForm ℓ ∉ J → linForm ℓ' ∉ J →
    IsFiniteProjection (J ⊔ Ideal.span {linForm ℓ - 1}) A →
    IsFiniteProjection (J ⊔ Ideal.span {linForm ℓ' - 1}) A' →
    Measurable w → (∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → w (t • x) = w x) →
      ∫⁻ y, ENNReal.ofReal (chartAbsDens (J ⊔ Ideal.span {linForm ℓ - 1}) A w
          (fun _ x => Real.log (h.dualNorm x)) y) =
        ∫⁻ y, ENNReal.ofReal (chartAbsDens (J ⊔ Ideal.span {linForm ℓ' - 1}) A' w
          (fun _ x => Real.log (h.dualNorm x)) y)
end
end GroundTheory.Heights₂.Heights


