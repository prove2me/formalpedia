-- Prove2me | solution 1 for GlobalTheory.T.span_automorphismConjugates_of_numberField_independent_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:03:15.172488+00:00
-- url     : https://prove2.me/submissions/015090a1-3dd9-4a5d-a335-9abb45a40cea

import Mathlib
import Definitions.hex_86.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanAutomorphismConjugatesOfNumberFieldIndepende
import Definitions.hex_91.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanAutomorphismConjugatesOfNumberFieldIndependeStatement
import Theorems.hex_17.hex_5b.Thm_GlobalTheory_ConjSpan_span_conj_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (ι : Type) [Fintype ι] (e : ι → ℂ), (∀ c : ι → K, ∑ i, σ (c i) * e i = 0 → c = 0) → Submodule.span ℂ {v : ι → ℂ | ∃ φ : ℂ ≃+* ℂ, (∀ x, φ (σ x) = σ x) ∧ v = fun i => φ (e i)} = ⊤ := by
  first | exact @GlobalTheory.ConjSpan.span_conj_eq_top | exact GlobalTheory.ConjSpan.span_conj_eq_top | (intros; apply GlobalTheory.ConjSpan.span_conj_eq_top <;> assumption)
end _root_.GlobalTheory.T
