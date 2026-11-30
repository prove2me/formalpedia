-- Prove2me | Definitions.hex_f8.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedFrameInChart
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedFrameInChart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:38:33.797789+00:00
-- url     : https://prove2.me/theorems/f8cb1690-6169-4f8a-8370-06459b111d8f
-- title:
--   Twisted Frame In Chart
-- statement:
--   Definitions and structural lemmas for Twisted Frame In Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistedFrameInChart.lean

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
namespace ChartFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end ChartFrame
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm


