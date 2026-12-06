-- Prove2me | Definitions.hex_54.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistSmoothCurve
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistSmoothCurve
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:48:27.793486+00:00
-- url     : https://prove2.me/theorems/54bf8524-bc87-5e67-8276-f711b269100d
-- title:
--   Frobenius Twist Smooth Curve
-- statement:
--   Definitions and structural lemmas for Frobenius Twist Smooth Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusTwistSmoothCurve.lean

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FrobTwistCurve
end GlobalTheory.FrobTwistCurve


