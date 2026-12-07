-- Prove2me | Definitions.hex_6e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormResidueSignMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormResidueSignMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:25.451643+00:00
-- url     : https://prove2.me/theorems/6eba40ed-6646-5acb-a287-47a13d9dd9f9
-- title:
--   Local Norm Residue Sign Mul
-- statement:
--   Definitions and structural lemmas for Local Norm Residue Sign Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormResidueSignMul.lean

import Mathlib
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_39.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemRangeNormStatement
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
namespace GlobalTheory
end GlobalTheory


