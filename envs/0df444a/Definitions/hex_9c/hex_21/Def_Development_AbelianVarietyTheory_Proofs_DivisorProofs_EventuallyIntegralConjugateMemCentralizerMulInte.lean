-- Prove2me | Definitions.hex_9c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralConjugateMemCentralizerMulInte
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralConjugateMemCentralizerMulInte
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:04:12.92984+00:00
-- url     : https://prove2.me/theorems/9c21f436-d603-5337-96ce-b30ce6325ed6
-- title:
--   Eventually Integral Conjugate Mem Centralizer Mul Inte
-- statement:
--   Definitions and structural lemmas for Eventually Integral Conjugate Mem Centralizer Mul Inte, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralConjugateMemCentralizerMulInte.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjSetLocalUnitaryEqDoubleCosetStatement
import Definitions.hex_7d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugationInvolutiveValuationPreservingStatement
import Definitions.hex_d6.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralLiftCoprimeDerivativeStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.BCT.GoodConj
end GlobalTheory.BCT.GoodConj


