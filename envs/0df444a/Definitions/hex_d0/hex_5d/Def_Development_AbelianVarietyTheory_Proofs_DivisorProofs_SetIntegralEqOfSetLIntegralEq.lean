-- Prove2me | Definitions.hex_d0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqOfSetLIntegralEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqOfSetLIntegralEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T04:14:24.257395+00:00
-- url     : https://prove2.me/theorems/d05d22c1-a07c-5e5d-ad1c-9975b805bb51
-- title:
--   Set Integral Eq Of Set LIntegral Eq
-- statement:
--   Definitions and structural lemmas for Set Integral Eq Of Set LIntegral Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqOfSetLIntegralEq.lean

import Mathlib
import Definitions.hex_fd.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularAndLintegralUnfoldOfLattice
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSetOfSmulMemEqZero
import Definitions.hex_95.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulMeasureInterSmulPreimageOfInvariantStatement
import Definitions.hex_5e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainUnfoldRefoldMeasureStatement
import Definitions.hex_b1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSmulPreimageFundamentalDomainEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Pointwise
namespace GlobalTheory.CovolIndep
variable {S X : Type} [Group S] [MeasurableSpace S] [MeasurableSpace X] [MulAction S X]
  [MeasurableSMul₂ S X]
end GlobalTheory.CovolIndep
namespace GlobalTheory.CovolIndep
variable {S X : Type} [Group S] [MeasurableSpace S] [MeasurableSpace X] [MulAction S X]
  [MeasurableSMul₂ S X]
end GlobalTheory.CovolIndep
namespace GlobalTheory
end GlobalTheory


