-- Prove2me | Definitions.hex_ff.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegVarBound
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegVarBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:34:55.099339+00:00
-- url     : https://prove2.me/theorems/ff062271-614a-568e-a085-8e741ee436e1
-- title:
--   PSlice Reg Var Bound
-- statement:
--   Definitions and structural lemmas for PSlice Reg Var Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegVarBound.lean

import Mathlib
import Definitions.hex_87.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegVarBound
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm
open scoped ContDiff
noncomputable section
namespace SliceRegVarBound
variable {n d : ℕ}
end SliceRegVarBound
end
end GroundTheory.Heights₂.Heights


