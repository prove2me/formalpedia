-- Prove2me | Definitions.hex_6f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLaplacianLocalFormulaSphere
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLaplacianLocalFormulaSphere
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T19:26:45.99206+00:00
-- url     : https://prove2.me/theorems/6ff3fbab-ec38-5b7f-929a-813d4fa56716
-- title:
--   Ddc Laplacian Local Formula Sphere
-- statement:
--   Definitions and structural lemmas for Ddc Laplacian Local Formula Sphere, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcLaplacianLocalFormulaSphere.lean

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory Filter
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff Real Topology
namespace GlobalTheory.BcUnique
end GlobalTheory.BcUnique


