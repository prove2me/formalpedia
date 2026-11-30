-- Prove2me | Definitions.hex_a4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqZeroOfForallApprox
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqZeroOfForallApprox
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:44:56.811683+00:00
-- url     : https://prove2.me/theorems/a4f324d0-812d-5aed-aba3-7fd18e1b2e65
-- title:
--   Integral Eq Zero Of Forall Approx
-- statement:
--   Definitions and structural lemmas for Integral Eq Zero Of Forall Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqZeroOfForallApprox.lean

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CuspLocApprox
variable {D : D7} {V : HSp D}
def LocApprox (V : HSp D) (f : GA D V → ℂ) : Prop :=
  ∀ C : Set (GA D V), IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (ψ : Fin n → GA D V → ℂ),
    (∀ l, Continuous (ψ l) ∧ (∀ γ ∈ GQ V, ∀ g, ψ l (γ * g) = ψ l g) ∧ IsCuspFun V (ψ l)) ∧
    ∀ x ∈ C, ‖f x - ∑ l, ψ l x‖ < ε
end GlobalTheory.CuspLocApprox
end


