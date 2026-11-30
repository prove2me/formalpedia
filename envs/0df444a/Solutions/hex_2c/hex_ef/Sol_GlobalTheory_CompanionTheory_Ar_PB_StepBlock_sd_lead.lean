-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepBlock.sd_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:13.566801+00:00
-- url     : https://prove2.me/submissions/8ba9f21f-b712-4463-9ccc-45ecbe946cb8

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
import Theorems.hex_17.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sd_congr
import Theorems.hex_e9.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sd_split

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepBlock
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepBlock
theorem _root_.solution {j : ℕ} {T : Matrix (Fin N) (Fin N) ℂ} (hT : IsBlockDiag j T) (m : ℕ) :
    sd T (Lt (N - j + m)) = sd T (Lt (N - j)) * sd T (Seg (N - j) (N - j + m)) := by
  rw [sd_split T (Lt (N - j + m)) (Lt (N - j)) (fun a b _ _ ha hb => hT a b fun e => ha (e.2 hb))]
  congr 1
  · exact sd_congr T fun a => by simp only [Lt]; omega
  · exact sd_congr T fun a => by simp only [Lt, Seg]; omega
end GlobalTheory.CompanionTheory.Ar.PB.StepBlock
