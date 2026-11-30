-- Prove2me | Definitions.hex_39.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsNormFnLogNormSecDiagSec
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_IsNormFnLogNormSecDiagSec
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:55:28.134651+00:00
-- url     : https://prove2.me/theorems/39164bfa-1f1c-5b18-bebd-27db197ed4c0
-- title:
--   Is Norm Fn Log Norm Sec Diag Sec
-- statement:
--   Definitions and structural lemmas for Is Norm Fn Log Norm Sec Diag Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsNormFnLogNormSecDiagSec.lean

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_28.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionStatement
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec


