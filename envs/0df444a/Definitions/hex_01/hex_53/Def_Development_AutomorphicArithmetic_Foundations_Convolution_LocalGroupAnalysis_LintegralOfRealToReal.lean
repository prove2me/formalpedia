-- Prove2me | Definitions.hex_01.hex_53.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_LintegralOfRealToReal
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_LintegralOfRealToReal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:11:13.735694+00:00
-- url     : https://prove2.me/theorems/015396a1-be56-5893-99bf-66e0dc278887
-- title:
--   Lintegral Of Real To Real
-- statement:
--   Definitions and structural lemmas for Lintegral Of Real To Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/LintegralOfRealToReal.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_1d.hex_66.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LintegralSwapNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo
open MeasureTheory
open scoped ENNReal
namespace UpperTheory.ConvolutionTheory.G
section
variable {X T : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
  [LocallyCompactSpace T] [T2Space T] [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
end
end UpperTheory.ConvolutionTheory.G


