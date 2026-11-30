-- Prove2me | Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:03:29.894408+00:00
-- url     : https://prove2.me/theorems/cc1a5cbd-2334-48d2-8b55-7f7784b0da07
-- title:
--   St Slice Level Set
-- statement:
--   Definitions and structural lemmas for St Slice Level Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StSliceLevelSet.lean

import Mathlib
import Definitions.hex_81.hex_07.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsSt
import Definitions.hex_fd.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutDecay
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
def SliceLevelSet.Statement : Prop :=
  ∀ (n e : ℕ) (h : HermNorm n) (W : Ideal (MvPolynomial (Fin n) ℂ))
    (g : MvPolynomial (Fin (e + 2) × Fin n) ℂ) (ℓ : Fin n → ℂ) (A : Matrix (Fin (e + 1)) (Fin n) ℂ)
    (ψ : ℝ → ℝ),
    IsProjPrime W → IsChowForm W (e + 2) g → linForm ℓ ∉ W →
    IsFiniteProjection (W ⊔ Ideal.span {linForm ℓ - 1}) A → Continuous ψ → HasCompactSupport ψ →
      Integrable (fun y => sheetSum (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x s =>
          |ψ (Real.log (h.dualNorm x)) *
            gradDens (fun _ : Fin e => (fun x => Real.log (h.dualNorm x)) ∘ s)
              ((fun x => Real.log (h.dualNorm x)) ∘ s) ((fun x => Real.log (h.dualNorm x)) ∘ s) y|) y) ∧
        (∫ y, sheetSum (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun x s =>
          |ψ (Real.log (h.dualNorm x)) *
            gradDens (fun _ : Fin e => (fun x => Real.log (h.dualNorm x)) ∘ s)
              ((fun x => Real.log (h.dualNorm x)) ∘ s) ((fun x => Real.log (h.dualNorm x)) ∘ s) y|) y) ≤
          (∫ y, chartAbsDens (W ⊔ Ideal.span {linForm ℓ - 1}) A (fun _ => 1)
              (fun _ x => Real.log (h.dualNorm x)) y) * ∫ r, |ψ r|
end
end GroundTheory.Heights₂.Heights


