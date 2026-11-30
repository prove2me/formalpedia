-- Prove2me | Definitions.hex_1c.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StepFactorNeZero
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_StepFactorNeZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:42.681794+00:00
-- url     : https://prove2.me/theorems/1cf04166-de53-59d4-850a-b14823d32cb5
-- title:
--   Step Factor Ne Zero
-- statement:
--   Definitions and structural lemmas for Step Factor Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/StepFactorNeZero.lean

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib


