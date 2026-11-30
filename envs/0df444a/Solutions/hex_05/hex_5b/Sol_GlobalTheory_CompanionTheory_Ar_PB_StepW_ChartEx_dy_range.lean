-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx.dy_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:08:04.986983+00:00
-- url     : https://prove2.me/submissions/b34d3ce8-a2b4-4b20-a6f7-558765fd5c4e

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_38.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumSqCompBlockMap
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_0a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloOnDivCongr
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_43.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMetricExplicitMatrixFormStatement
import Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBlockMetricOffBoundaryStatement
import Definitions.hex_b0.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMetricGrassmannChartLocalStatement
import Definitions.hex_03.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMetricRowEchelonLocalStatement
import Definitions.hex_97.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackFirstStatement
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackThird

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n : ℕ}
  {BM : BaseMetric M n} {p : Ψ × Fin N} {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]
  {κ : Kk → K} {v : (Σ k, ιk k) → (Σ k, ι k)} {e : ℕ} {R : AnLogRes (mCoordIdeal (y ∘ v)) ⊤ e}
  {pr : R.X → BM.Rb.X}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx
theorem _root_.solution (hyp : IsStepHyp M BM p κ v R pr) (k : K) (h : M.dy p k ≠ 0) : k ∈ Set.range κ := by
  by_cases hk : ∀ p', M.blk p' ≠ some k
  · exact hyp.2.1 k (Or.inl hk)
  · by_cases hp : M.blk p = some k
    · exact hyp.2.1 k (Or.inr hp)
    · exact (h ((dif_neg hk).trans (if_neg hp))).elim
end GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx
