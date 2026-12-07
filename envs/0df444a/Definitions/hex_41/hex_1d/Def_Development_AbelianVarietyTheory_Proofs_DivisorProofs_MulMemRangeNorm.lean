-- Prove2me | Definitions.hex_41.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemRangeNorm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemRangeNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:50:21.876852+00:00
-- url     : https://prove2.me/theorems/411ddd0b-6f2f-5e85-9ad6-d404d3971ac2
-- title:
--   Mul Mem Range Norm
-- statement:
--   Definitions and structural lemmas for Mul Mem Range Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulMemRangeNorm.lean

import Mathlib
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_29.hex_6a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
namespace GlobalTheory.KSp.NormIndex
open Neutral.B1
end GlobalTheory.KSp.NormIndex


