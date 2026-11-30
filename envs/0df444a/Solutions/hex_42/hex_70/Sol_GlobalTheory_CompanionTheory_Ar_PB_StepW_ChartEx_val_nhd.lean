-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx.val_nhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:12:54.436465+00:00
-- url     : https://prove2.me/submissions/99141f63-07d7-4c34-934b-57c6b0b1ec8e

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
import Theorems.hex_2b.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_holo_mono
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_zc_holo
import Theorems.hex_ed.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_base_mem
import Theorems.hex_2e.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_dom_open
import Theorems.hex_73.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_base_mem
import Theorems.hex_b6.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ValHolo_holoOn_valAt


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
theorem _root_.solution (hyp : IsStepHyp M BM p κ v R pr) (x y₀ : R.X) (l : Fin BM.q)
    (h₀ : y₀ ∈ R.U x ∩ pr ⁻¹' BM.O l) (s : M.Ω)
    (hs : RegAt M.x (mCoordIdeal (basePart M.blk (zc v R x y₀))) s) :
    ∃ W' : Set R.X, IsOpen W' ∧ y₀ ∈ W' ∧ W' ⊆ R.U x ∩ pr ⁻¹' BM.O l ∧
      R.A.HoloOn W' fun t => valAt M.x s (basePart M.blk (zc v R x t)) :=
  ValHolo.holoOn_valAt _ _ M.Ω M.x s e R.X R.A _ (fun t => basePart M.blk (zc v R x t)) y₀ (dom_open hyp x l) h₀
    (fun q => holo_mono (zc_holo hyp.1 x ⟨q.1.1, q.2⟩) Set.inter_subset_left)
    (fun _ ht => base_mem hyp ht.1) hs
end GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx
