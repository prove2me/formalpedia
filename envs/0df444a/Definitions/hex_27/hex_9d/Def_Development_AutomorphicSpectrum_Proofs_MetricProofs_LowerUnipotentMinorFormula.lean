-- Prove2me | Definitions.hex_27.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentMinorFormula
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentMinorFormula
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T23:30:33.202764+00:00
-- url     : https://prove2.me/theorems/279db2a0-5089-53f9-9cd0-8b0430468f83
-- title:
--   Lower Unipotent Minor Formula
-- statement:
--   Definitions and structural lemmas for Lower Unipotent Minor Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LowerUnipotentMinorFormula.lean

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.LowMinor
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N : ℕ}
end GlobalTheory.CompanionTheory.Ar.PB.WMan.LowMinor


