-- Prove2me | Definitions.hex_be.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_GeoAbs
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_GeoAbs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:44:37.964804+00:00
-- url     : https://prove2.me/theorems/becf1ee5-0b95-5723-9fb9-8b4900e04b10
-- title:
--   Geo Abs
-- statement:
--   Definitions and structural lemmas for Geo Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/GeoAbs.lean

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ChangeVar
import Definitions.hex_20.hex_eb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_PushTest
import Definitions.hex_08.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_QuotAny
import Definitions.hex_7b.hex_06.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_QuotFin
import Definitions.hex_c7.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Rg.Tf.Geo
open scoped ENNReal Pointwise
namespace UpperTheory.ConvolutionTheory.L1
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
end
end UpperTheory.ConvolutionTheory.L1


