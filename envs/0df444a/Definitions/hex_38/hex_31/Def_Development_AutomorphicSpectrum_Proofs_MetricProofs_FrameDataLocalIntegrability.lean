-- Prove2me | Definitions.hex_38.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalIntegrability
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalIntegrability
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T03:55:51.134685+00:00
-- url     : https://prove2.me/theorems/38310e68-9eb8-5145-93c9-1de3fd6226ee
-- title:
--   Frame Data Local Integrability
-- statement:
--   Definitions and structural lemmas for Frame Data Local Integrability, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameDataLocalIntegrability.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_aa.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionOpenStatement
import Definitions.hex_bb.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalDegreeEstimateStatement
import Definitions.hex_e5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PMatStepColsEntryStatement
import Definitions.hex_2b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJLowerUniSwapStatement
import Definitions.hex_9e.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourth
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
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.ChartRead
end GlobalTheory.CompanionTheory.Ar.PB.PFl.ChartRead


