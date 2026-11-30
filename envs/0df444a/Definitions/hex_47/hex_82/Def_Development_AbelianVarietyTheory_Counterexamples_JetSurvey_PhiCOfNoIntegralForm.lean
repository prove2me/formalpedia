-- Prove2me | Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PhiCOfNoIntegralForm
-- name    : Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PhiCOfNoIntegralForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T04:28:26.308461+00:00
-- url     : https://prove2.me/theorems/4782371c-678e-5a59-946b-15d53f3e559e
-- title:
--   Phi COf No Integral Form
-- statement:
--   Definitions and structural lemmas for Phi COf No Integral Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/PhiCOfNoIntegralForm.lean

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FunctionalValuesNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ModuliIntegralCharts
open GlobalTheory.LeastExponentCompare
open scoped Pointwise
namespace GlobalTheory.LeastExponentProbe
variable {E : Type} [Field E] [NumberField E] {cj : E → E}
variable {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
def vals (b : SymB cj Y) : Set ℝ := {x | ∃ l : SymB cj Y →ₗ[ℝ] ℝ,
    (∀ β : SymB cj Y, (∀ a c, ∃ z : ℤ, (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a c = z) → ∃ z : ℤ, l β = z) ∧
    (∀ β : SymB cj Y, (∀ a, 0 ≤ (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a a) → β ≠ 0 → 0 < l β) ∧ x = l b}
section CM
variable [IsCMField E] [Module.Finite (𝓞 E) Y] [Module.Projective (𝓞 E) Y]
def trForm (h : IsConj cj) : SymB cj (𝓞 E) := (formsEquiv (𝓞 E) h).symm (GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.traceForm E)
end CM
end GlobalTheory.LeastExponentProbe
end


