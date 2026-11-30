-- Prove2me | Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationCurvatureBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationCurvatureBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:32:16.142789+00:00
-- url     : https://prove2.me/theorems/32e933ea-7247-49b0-994d-f421a235a88f
-- title:
--   Interpolation Curvature Bound
-- statement:
--   Definitions and structural lemmas for Interpolation Curvature Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolationCurvatureBound.lean

import Mathlib
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_24.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricCurvatureBoundStatement
import Definitions.hex_df.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBoundStatement
import Definitions.hex_c5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutWeightContDiffOnMemIcc
import Definitions.hex_6f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricPositiveStatement
import Definitions.hex_bd.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationAgreesFarStatement
import Definitions.hex_e4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation
open scoped ComplexOrder ContDiff
noncomputable section
namespace GlobalTheory.InterpCurv
end GlobalTheory.InterpCurv


