-- Prove2me | Definitions.hex_d0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricCurvatureBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricCurvatureBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:55:15.532428+00:00
-- url     : https://prove2.me/theorems/d0f3c49c-a75b-465d-86e3-de98f1de79ec
-- title:
--   Interpolated Metric Curvature Bound
-- statement:
--   Definitions and structural lemmas for Interpolated Metric Curvature Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedMetricCurvatureBound.lean

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_b8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormulaStatement
import Definitions.hex_a8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifferenceStatement
import Definitions.hex_96.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitianStatement
import Definitions.hex_ea.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormConstantFormulaStatement
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomyStatement
import Definitions.hex_ae.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationPositiveFrameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
namespace GlobalTheory.InterpCurvBound
end GlobalTheory.InterpCurvBound


