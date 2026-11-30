-- Prove2me | solution 1 for GlobalTheory.T.affine_change_fundamentalDomain_mean_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:13:05.985875+00:00
-- url     : https://prove2.me/submissions/dc19fae6-838f-4792-b630-bccadc6f4469

import Mathlib
import Definitions.hex_47.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AffineChangeFundamentalDomainMeanPeriodic
import Mathlib
import Definitions.hex_6a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AffineChangeFundamentalDomainMeanPeriodicStatement
import Theorems.hex_ce.hex_ac.Thm_GlobalTheory_AffineMean_affine_fundamentalDomain_mean


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (Λ' Λ₁ : AddSubgroup (Fin g → ℂ)) (Fd' : Set (Fin g → ℂ)) (L : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (c : Fin g → ℂ) (f : (Fin g → ℂ) → ℝ), Countable Λ' → (∀ z, L z ∈ Λ' ↔ z ∈ Λ₁) → IsAddFundamentalDomain Λ' Fd' volume → (∀ a ∈ Λ', ∀ z, f (z + a) = f z) → (∫ z in Fd', f z) / (volume Fd').toReal = 1 → IsAddFundamentalDomain Λ₁ ((fun z => L z + c) ⁻¹' Fd') volume ∧ (∫ z in (fun z => L z + c) ⁻¹' Fd', f (L z + c)) / (volume ((fun z => L z + c) ⁻¹' Fd')).toReal = 1 := by
  first | exact @GlobalTheory.AffineMean.affine_fundamentalDomain_mean | exact GlobalTheory.AffineMean.affine_fundamentalDomain_mean | (intros; apply GlobalTheory.AffineMean.affine_fundamentalDomain_mean <;> assumption)
end _root_.GlobalTheory.T
