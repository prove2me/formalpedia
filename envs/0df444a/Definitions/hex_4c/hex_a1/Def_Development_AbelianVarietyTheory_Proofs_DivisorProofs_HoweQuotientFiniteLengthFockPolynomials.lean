-- Prove2me | Definitions.hex_4c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweQuotientFiniteLengthFockPolynomials
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweQuotientFiniteLengthFockPolynomials
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:08:14.891087+00:00
-- url     : https://prove2.me/theorems/4ca17a85-1cfb-52e3-9067-a22b5559a15f
-- title:
--   Howe Quotient Finite Length Fock Polynomials
-- statement:
--   Definitions and structural lemmas for Howe Quotient Finite Length Fock Polynomials, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweQuotientFiniteLengthFockPolynomials.lean

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_4b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionsLieRationalWeightsCommuteStatement
import Definitions.hex_de.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionIsLocallyBlockUnitaryStatement
import Definitions.hex_2c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSecondActionQuadraticIdentityModCoinvariantsStatement
import Definitions.hex_ca.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegTransposeFockSecondActionQuadraticModCoinvariStatement
import Definitions.hex_9c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantKernelStableAndAdmissibleStatement
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantsHighestWeightCyclicMultiplicityOStatement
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
namespace GlobalTheory.HoweR
end GlobalTheory.HoweR


