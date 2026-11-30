-- Prove2me | solution 1 for GlobalTheory.T.theta_series_summable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:46:45.134855+00:00
-- url     : https://prove2.me/submissions/97d9f41b-ee95-4a10-87cf-65e4d55e3d32

import Mathlib
import Definitions.hex_32.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummable
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_ff.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummableStatement
import Theorems.hex_37.hex_8c.Thm_GlobalTheory_CompanionTheory_SW_ThetaSum_theta_summable_and_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F], ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) (B : Matrix ι ι F) (ρ : InfinitePlace F → (F →+* ℝ)) (P : InfinitePlace F → Matrix ι ι ℝ), QSetup M B ρ P → ∀ (gf : Matrix ι ι (A F)) (gi : InfinitePlace F → Matrix ι ι ℝ), IsOrth B ρ gf gi → ∀ τ : InfinitePlace F → ℂ, (∀ w, 0 < (τ w).im) → (∀ φ : (ι → A F) → ℂ, SB φ → Summable fun x => ‖thTerm B ρ P gf gi φ τ x‖) ∧ ∃ φ : (ι → A F) → ℂ, SB φ ∧ theta B ρ P gf gi φ τ ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.SW.ThetaSum.theta_summable_and_ne_zero | exact GlobalTheory.CompanionTheory.SW.ThetaSum.theta_summable_and_ne_zero | (intros; apply GlobalTheory.CompanionTheory.SW.ThetaSum.theta_summable_and_ne_zero <;> assumption)
end _root_.GlobalTheory.T
