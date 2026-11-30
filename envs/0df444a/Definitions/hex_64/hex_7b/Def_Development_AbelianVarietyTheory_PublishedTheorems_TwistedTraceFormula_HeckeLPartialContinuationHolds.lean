-- Prove2me | Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T02:27:04.963546+00:00
-- url     : https://prove2.me/theorems/647bccb8-4cbd-5926-a605-43500f01736e
-- title:
--   Hecke LPartial Continuation Holds
-- statement:
--   Definitions and structural lemmas for Hecke LPartial Continuation Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HeckeLPartialContinuationHolds.lean

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DedekindZetaEulerProductMulSubOneEntireNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar)
open GlobalTheory.LFun GlobalTheory.HeckeOne
open GlobalTheory.CMVal (eulerFactor IsHeckeL)
namespace GlobalTheory.Published
def HeckeLPartialContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Set (HeightOneSpectrum (𝓞 K))), T.Finite →
    (∀ χ : HChar K, χ.IsUnitary → (¬ ∃ t : ℝ, IsNormPow χ t) →
      ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s : ℂ, 1 < s.re → Λ s = heckeL T χ s) ∧ ∀ s : ℂ, 1 ≤ s.re → Λ s ≠ 0) ∧
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * zetaOff T s) ∧
      ∀ s : ℂ, 1 ≤ s.re → Z s ≠ 0
end GlobalTheory.Published
namespace GlobalTheory.HeckePartial
variable {K : Type} [Field K] [NumberField K]
def removed (T : Finset (HeightOneSpectrum (𝓞 K))) (χ : HChar K) (s : ℂ) : ℂ :=
  ∏ w ∈ T, eulerPoly (heckeFam χ w) (npow w (-s))
end GlobalTheory.HeckePartial
end


