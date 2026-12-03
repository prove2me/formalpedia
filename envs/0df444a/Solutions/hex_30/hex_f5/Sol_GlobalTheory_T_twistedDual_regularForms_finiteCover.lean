-- Prove2me | solution 1 for GlobalTheory.T.twistedDual_regularForms_finiteCover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T04:45:07.351422+00:00
-- url     : https://prove2.me/submissions/cbd032ab-e7bf-4b16-ac31-b47f352eacda

import Mathlib
import Definitions.hex_84.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedDualRegularFormsFiniteCover
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_88.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedDualRegularFormsFiniteCoverStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x → ∀ (τ : DR k K →ₗ[K] K), IsTop k K x τ → ∀ I : Finset (Fin (d + 1)), I.Nonempty → ∀ p q : ℕ, p + q = d → ∀ y ∈ ⋀[K]^q Ω[K⁄k], (∀ a ∈ omB k K (rB k K x I) p, Algebra.trace F K (τ (a * y)) ∈ omA k x I) ↔ y ∈ omB k K (rB k K x I) q := by
  first | (exact @GlobalTheory.PD.twistedDual_omB) | (exact GlobalTheory.PD.twistedDual_omB) | (intros; apply GlobalTheory.PD.twistedDual_omB  <;> assumption)
end _root_.GlobalTheory.T
