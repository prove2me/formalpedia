-- Prove2me | Definitions.hex_8c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityCharactersFockTensorProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityCharactersFockTensorProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:31:21.944708+00:00
-- url     : https://prove2.me/theorems/8ce3db66-3321-5f08-bee3-117fb77d95bb
-- title:
--   Howe Duality Characters Fock Tensor Product
-- statement:
--   Definitions and structural lemmas for Howe Duality Characters Fock Tensor Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweDualityCharactersFockTensorProduct.lean

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweQuotientFiniteLengthFockPolynomialsStatement
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthTensorProductFactorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
namespace GlobalTheory
end GlobalTheory


