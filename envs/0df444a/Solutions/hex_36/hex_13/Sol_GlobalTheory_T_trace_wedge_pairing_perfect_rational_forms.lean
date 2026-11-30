-- Prove2me | solution 1 for GlobalTheory.T.trace_wedge_pairing_perfect_rational_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:02:51.847763+00:00
-- url     : https://prove2.me/submissions/3c8311b2-0f70-4e80-8d7c-0d6b78cf2fea

import Mathlib
import Definitions.hex_e2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceWedgePairingPerfectRationalForms
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_03.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceWedgePairingPerfectRationalFormsStatement
import Theorems.hex_03.hex_86.Thm_GlobalTheory_PD_IsFinCover_trace_wedge_perfect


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
theorem _root_.solution : ∀ (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x → ∀ (τ : DR k K →ₗ[K] K), IsTop k K x τ → ∀ p q : ℕ, p + q = d → (∀ y ∈ ⋀[K]^q Ω[K⁄k], (∀ a ∈ ⋀[K]^p Ω[K⁄k], Algebra.trace F K (τ (a * y)) = 0) → y = 0) ∧ Module.finrank K (⋀[K]^p Ω[K⁄k]) = Module.finrank K (⋀[K]^q Ω[K⁄k]) ∧ FiniteDimensional K (⋀[K]^p Ω[K⁄k]) := by
  first | (exact @GlobalTheory.PD.IsFinCover.trace_wedge_perfect) | (exact GlobalTheory.PD.IsFinCover.trace_wedge_perfect) | (intros; apply GlobalTheory.PD.IsFinCover.trace_wedge_perfect <;> assumption)
end _root_.GlobalTheory.T
