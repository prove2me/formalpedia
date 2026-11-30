-- Prove2me | Definitions.hex_96.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorIntertwiningEqZeroOfLeft
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorIntertwiningEqZeroOfLeft
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:14:01.724519+00:00
-- url     : https://prove2.me/theorems/96dd29a5-cf76-52a3-b328-1d90a28e133b
-- title:
--   Outer Tensor Intertwining Eq Zero Of Left
-- statement:
--   Definitions and structural lemmas for Outer Tensor Intertwining Eq Zero Of Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterTensorIntertwiningEqZeroOfLeft.lean

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenericDetPowMulHw
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyDirectSumEquivOfFinrankLe
import Definitions.hex_32.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSemisimpleRepresentationTprodOfIsIrreducibleAl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching GlobalTheory.GLDuality
open Formalism.REAL (fockF)
open scoped DirectSum TensorProduct Kronecker Matrix
namespace GlobalTheory
end GlobalTheory


