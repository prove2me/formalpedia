-- Prove2me | Definitions.hex_f8.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingWeightRegFamilyTransport
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SingWeightRegFamilyTransport
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:50:35.876643+00:00
-- url     : https://prove2.me/theorems/f8d7f910-610d-5c9c-81ff-26f8fb7d150d
-- title:
--   Sing Weight Reg Family Transport
-- statement:
--   Definitions and structural lemmas for Sing Weight Reg Family Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SingWeightRegFamilyTransport.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_7f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBlocks
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
namespace GlobalTheory.CompanionTheory.Ar.PB.Transport
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end GlobalTheory.CompanionTheory.Ar.PB.Transport


