-- Prove2me | Definitions.hex_4c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionTensorObjDual
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionTensorObjDual
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:48:37.92224+00:00
-- url     : https://prove2.me/theorems/4c8ed26c-6fb9-5772-be12-5cd56f316c40
-- title:
--   Smooth Of Relative Dimension Tensor Obj Dual
-- statement:
--   Definitions and structural lemmas for Smooth Of Relative Dimension Tensor Obj Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfRelativeDimensionTensorObjDual.lean

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_d5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SmoothOfRelativeDimensionTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.TensorDualDim
end GlobalTheory.TensorDualDim


