-- Prove2me | Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPolynomialsToProductVariablesInjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPolynomialsToProductVariablesInjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:33:19.134485+00:00
-- url     : https://prove2.me/theorems/d4046699-ec43-5a1a-8519-262a04def66f
-- title:
--   Tensor Polynomials To Product Variables Injective
-- statement:
--   Definitions and structural lemmas for Tensor Polynomials To Product Variables Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPolynomialsToProductVariablesInjective.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical
noncomputable section
namespace GlobalTheory.CCRFock
open MvPolynomial
end GlobalTheory.CCRFock


