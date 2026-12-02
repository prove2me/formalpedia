-- Prove2me | Definitions.hex_57.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelNormalFormOfHermitian
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelNormalFormOfHermitian
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T17:28:47.042184+00:00
-- url     : https://prove2.me/theorems/571d4043-2d0b-5141-9609-0f5b175b86a6
-- title:
--   Siegel Normal Form Of Hermitian
-- statement:
--   Definitions and structural lemmas for Siegel Normal Form Of Hermitian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelNormalFormOfHermitian.lean

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord
variable {I : Type} [Fintype I] [DecidableEq I]
end GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord


