-- Prove2me | solution 2 for GlobalTheory.T.flag_analytic_data_fubini_study
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:13.601883+00:00
-- url     : https://prove2.me/submissions/27a0cef7-f4e3-460f-9288-79fa15752856

import Mathlib
import Definitions.hex_37.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDataFubiniStudy
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_14.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDataFubiniStudyStatement
import Theorems.hex_37.hex_56.Thm_GlobalTheory_CompanionTheory_Relay_flag_analytic_data_fubini_study


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n), IsArithVar (mCoordIdeal y) (d + 2) → d + 1 = n + Fintype.card Ψ * (j.choose 2 + (N - j).choose 2) → bdry BM.s = ∅ → (∀ p, BM.hom p = fsHerm ι (M.dy p)) → ∃ FA : FlagAn BM d, ∀ p t, FA.Re.line (some p) t = fsHerm ι (M.dy p) := by
  first | exact @GlobalTheory.CompanionTheory.Relay.flag_analytic_data_fubini_study | exact GlobalTheory.CompanionTheory.Relay.flag_analytic_data_fubini_study | (intros; apply GlobalTheory.CompanionTheory.Relay.flag_analytic_data_fubini_study <;> assumption)
end _root_.GlobalTheory.T
