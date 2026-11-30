-- Prove2me | solution 1 for GlobalTheory.T.eigen_projector_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:25:14.259419+00:00
-- url     : https://prove2.me/submissions/3810f26a-1af3-4e9a-8a18-a688f0f30129

import Mathlib
import Definitions.hex_ec.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorDenominator
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_c9.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorDenominatorStatement
import Theorems.hex_ab.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_exists_eigen_op_uniform


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], ∃ D : ℕ, 0 < D ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] (V : Type) [AddCommGroup V] [Module Ω V] (ρ : 𝓞 E →+* Module.End Ω V) (σ : 𝓞 E →+* Ω), ∃ T ∈ Sandwich.opRing ρ σ, (∀ v, T v ∈ eigSp ρ σ) ∧ ∀ v ∈ eigSp ρ σ, T v = (D : Ω) • v := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Sandwich.exists_eigen_op_uniform | exact GlobalTheory.CompanionTheory.Ar.Sandwich.exists_eigen_op_uniform | (intros; apply GlobalTheory.CompanionTheory.Ar.Sandwich.exists_eigen_op_uniform <;> assumption)
end _root_.GlobalTheory.T
