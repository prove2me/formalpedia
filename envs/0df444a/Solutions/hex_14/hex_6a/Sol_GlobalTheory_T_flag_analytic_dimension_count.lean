-- Prove2me | solution 1 for GlobalTheory.T.flag_analytic_dimension_count
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:59:34.474716+00:00
-- url     : https://prove2.me/submissions/3bb154f9-4b20-431b-9014-b4fac2fc1251

import Mathlib
import Definitions.hex_70.hex_61.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDimensionCount
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_d9.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDimensionCountStatement
import Theorems.hex_4b.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_flagAn_dim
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
set_option maxHeartbeats 1000000
theorem solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d), d + 1 = n + Fintype.card Ψ * (j.choose 2 + (N - j).choose 2) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.WSq.flagAn_dim | exact GlobalTheory.CompanionTheory.Ar.PB.WSq.flagAn_dim | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.WSq.flagAn_dim <;> assumption)
