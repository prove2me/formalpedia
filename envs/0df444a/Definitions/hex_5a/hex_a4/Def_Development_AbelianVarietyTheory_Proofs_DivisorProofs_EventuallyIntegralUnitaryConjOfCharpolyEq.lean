-- Prove2me | Definitions.hex_5a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralUnitaryConjOfCharpolyEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralUnitaryConjOfCharpolyEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:18:22.419198+00:00
-- url     : https://prove2.me/theorems/5aa4875e-c0fc-51ca-ba84-ed41367fda70
-- title:
--   Eventually Integral Unitary Conj Of Charpoly Eq
-- statement:
--   Definitions and structural lemmas for Eventually Integral Unitary Conj Of Charpoly Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralUnitaryConjOfCharpolyEq.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_04.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyUnitaryConjOfSameEllipticCharpolyInert
import Definitions.hex_8b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjOfCharpolyLocal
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
namespace GlobalTheory.BCT.IntUnitConj
end GlobalTheory.BCT.IntUnitConj


