-- Prove2me | solution 1 for GlobalTheory.T.flag_degree_linear_functionals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:30:22.940451+00:00
-- url     : https://prove2.me/submissions/178be04c-13b1-48d6-ae2f-53a559160cc6

import Mathlib
import Definitions.hex_cc.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeLinearFunctionals
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_74.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeLinearFunctionalsStatement
import Theorems.hex_3b.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Top_degFl_Sh_Tot_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ), (∃ Φ : RP Ψ N →ₗ[ℝ] ℝ, ∀ F, Φ F = degFl F) ∧ (∀ (j : ℕ) (τ : Ψ), ∃ Φ : RP Ψ N →ₗ[ℝ] ℝ, ∀ F, Φ F = Sh j τ F) ∧ (∀ τ : Ψ, ∃ Φ : RP Ψ N →ₗ[ℝ] ℝ, ∀ F, Φ F = Tot τ F) ∧ ∀ (d : ℕ) (F : RP Ψ N), F.IsHomogeneous d → d ≠ dimFl Ψ N → degFl F = 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.degFl_Sh_Tot_linear | exact GlobalTheory.CompanionTheory.Ar.Top.degFl_Sh_Tot_linear | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.degFl_Sh_Tot_linear <;> assumption)
end _root_.GlobalTheory.T
