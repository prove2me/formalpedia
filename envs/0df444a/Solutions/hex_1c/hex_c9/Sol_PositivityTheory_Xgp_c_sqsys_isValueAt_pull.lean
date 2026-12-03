-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.isValueAt_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:00:44.950939+00:00
-- url     : https://prove2.me/submissions/5c139b40-0935-40df-9c2f-6599751907e2

import Mathlib
import Definitions.hex_49.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinth
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Definitions.hex_1e.hex_55.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LocalAnalyticSectionCoords
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Theorems.hex_04.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_eval_rename_block
import Theorems.hex_f2.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_isMultiHomog_rename_block
import Theorems.hex_df.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_eval_rename_block
import Theorems.hex_29.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_isMultiHomog_rename_block
import Theorems.hex_1a.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_Pt_isMultiHomog_rename_block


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution {L : Type} [Field L] {κ : K → K'} {v : (Σ k, ι k) → Σ k, ι' k} (hv : IsBlockMap κ v)
    {w : (Σ k, ι' k) → L} {z : (Σ k, ι' k) → ℂ} {s : L} {r : ℂ} (h : IsValueAt (w ∘ v) s (z ∘ v) r) :
    IsValueAt w s z r := by
  obtain ⟨d, g, h, hg, hh, h1, h2, h3, rfl⟩ := h
  refine ⟨_, rename v g, rename v h, CPts.isMultiHomog_rename_block hv hg, CPts.isMultiHomog_rename_block hv hh,
    ?_, ?_, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]
  · rwa [CPts.eval_rename_block]
  · rw [CPts.eval_rename_block, CPts.eval_rename_block]
end PositivityTheory.Xgp.c_sqsys
