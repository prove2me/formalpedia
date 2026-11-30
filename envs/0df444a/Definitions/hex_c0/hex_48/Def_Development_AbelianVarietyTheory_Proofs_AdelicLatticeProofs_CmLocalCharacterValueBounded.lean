-- Prove2me | Definitions.hex_c0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmLocalCharacterValueBounded
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmLocalCharacterValueBounded
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:02:17.000864+00:00
-- url     : https://prove2.me/theorems/c0480578-487a-52c9-a600-4f07af787171
-- title:
--   Cm Local Character Value Bounded
-- statement:
--   Definitions and structural lemmas for Cm Local Character Value Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CmLocalCharacterValueBounded.lean

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_6a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmExtensionAdelesStandardModelDictionaryStatement
import Definitions.hex_b0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPrimeIdempotentCMFieldStatement
import Definitions.hex_15.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PrimeIdempotentEqIndicatorPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Complex Classical HeckeCharacterZeroLocus.ThmBIn
open scoped TensorProduct ContDiff nonZeroDivisors
namespace GlobalTheory.HeckeUnif
end GlobalTheory.HeckeUnif


