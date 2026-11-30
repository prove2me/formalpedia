-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepBlock.gramLog_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:14:06.367377+00:00
-- url     : https://prove2.me/submissions/709f0a00-ed97-49a9-9c33-1163a8c68ae6

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
import Theorems.hex_2a.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sd_pos
import Theorems.hex_2c.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_pos_norm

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
theorem _root_.solution {j : ℕ} {Pi G h : Matrix (Fin N) (Fin N) ℂ} (hP : IsPeriodGram j Pi G)
    (hh : IsBlockDiag j h) (hH : (hᴴ * G * h).PosDef) (k : ℕ) :
    gramLog (sigForm N j) k (Pi * h) = (1 / 2) * Real.log (sd (hᴴ * G * h) (Lt k)).re := by
  unfold gramLog
  rw [hP.2 h hh k, ← pos_norm (sd_pos hH (Lt k))]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.StepBlock
