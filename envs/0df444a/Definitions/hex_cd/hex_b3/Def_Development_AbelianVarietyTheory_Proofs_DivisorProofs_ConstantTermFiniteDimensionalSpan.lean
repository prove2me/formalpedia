-- Prove2me | Definitions.hex_cd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermFiniteDimensionalSpan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermFiniteDimensionalSpan
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T05:55:55.238232+00:00
-- url     : https://prove2.me/theorems/cdb31c45-7f45-5abb-b0f7-750039089fd0
-- title:
--   Constant Term Finite Dimensional Span
-- statement:
--   Definitions and structural lemmas for Constant Term Finite Dimensional Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermFiniteDimensionalSpan.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainMeasureFinite
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_14.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceCuspFormStatement
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceContinuousInvariantStatement
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenDiagonalSliceLevelSubgroupStatement
import Definitions.hex_a3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceLeviRestrictionStatement
import Definitions.hex_60.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceLeviModerateGrowthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
namespace GlobalTheory.SliceTwo
open GlobalTheory.LeviGA
end GlobalTheory.SliceTwo
namespace GlobalTheory.HCFct
open GlobalTheory.SliceTwo
end GlobalTheory.HCFct
end


