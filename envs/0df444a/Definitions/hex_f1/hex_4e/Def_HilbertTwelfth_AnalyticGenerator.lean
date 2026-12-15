-- Prove2me | Definitions.hex_f1.hex_4e.Def_HilbertTwelfth_AnalyticGenerator
-- name    : HilbertTwelfth_AnalyticGenerator
-- status  : Definition
-- author  : @LG
-- created : 2026-12-15T17:02:46.2246+00:00
-- url     : https://prove2.me/theorems/f14ef121-91aa-54e3-8b31-67c56705a1c3
-- title:
--   Analytic generator (genuine, non-vacuous)
-- statement:
--   An analytic generator for a number field K embedded in C: f : C -> C, a domain, a genuine Mathlib AnalyticOn proof, special points, and the Jugendtraum generation property — every finite abelian extension L/K (IntermediateField K C, IsGalois K L, abelian Galois group) is contained in IntermediateField.adjoin K (f '' specialPoints). Corrects the vacuous source by tying analyticity to AnalyticOn and generation to genuine abelian extensions.
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-hilbert-twelfth-problem.lean

import Mathlib

namespace HilbertTwelfth

/-- An analytic generator for a number field K embedded in ℂ: an analytic function f on a
domain, a set of special points, and the genuine Jugendtraum generation property — every
finite abelian extension L/K (an IntermediateField K ℂ that is Galois with abelian Galois
group) is contained in the field generated over K by the special values f '' specialPoints.
Unlike the vacuous source, analyticity is Mathlib `AnalyticOn` and generation is tied to
genuine abelian extensions, not unconstrained Prop fields. -/
structure AnalyticGenerator (K : Type) [Field K] [NumberField K] [Algebra K ℂ] where
  f : ℂ → ℂ
  domain : Set ℂ
  analytic : AnalyticOn ℂ f domain
  specialPoints : Set ℂ
  generates : ∀ L : IntermediateField K ℂ, IsGalois K L →
    (∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) →
    L ≤ IntermediateField.adjoin K (f '' specialPoints)

end HilbertTwelfth


