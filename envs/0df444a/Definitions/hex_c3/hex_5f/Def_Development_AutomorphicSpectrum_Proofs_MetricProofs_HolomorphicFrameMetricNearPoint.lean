-- Prove2me | Definitions.hex_c3.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicFrameMetricNearPoint
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicFrameMetricNearPoint
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:56:57.750651+00:00
-- url     : https://prove2.me/theorems/c35f4bc8-edd9-598a-89d0-f8e961017e82
-- title:
--   Holomorphic Frame Metric Near Point
-- statement:
--   Definitions and structural lemmas for Holomorphic Frame Metric Near Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicFrameMetricNearPoint.lean

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_0a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloOnDivCongr
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Factor
section Holo
variable {e : ℕ} {S : Type} [TopologicalSpace S]
end Holo
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Factor


