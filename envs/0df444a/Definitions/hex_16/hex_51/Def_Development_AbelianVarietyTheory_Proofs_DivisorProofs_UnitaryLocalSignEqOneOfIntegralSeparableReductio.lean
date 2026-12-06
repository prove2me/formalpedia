-- Prove2me | Definitions.hex_16.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalSignEqOneOfIntegralSeparableReductio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalSignEqOneOfIntegralSeparableReductio
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:10:16.854367+00:00
-- url     : https://prove2.me/theorems/16513a0e-2973-5595-b67d-65388cc53bad
-- title:
--   Unitary Local Sign Eq One Of Integral Separable Reductio
-- statement:
--   Definitions and structural lemmas for Unitary Local Sign Eq One Of Integral Separable Reductio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLocalSignEqOneOfIntegralSeparableReductio.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_d5.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdIntegralMonicCoprimeDerivativeBezoutFactorStatement
import Definitions.hex_53.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAevalKernelsOrthogonalOfCoprimeStatement
import Definitions.hex_49.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalProjectionIntegralAdicStatement
import Definitions.hex_18.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenOrdLConjGramDetOfUnitGramAdicCompletionStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.BCT
end GlobalTheory.BCT


