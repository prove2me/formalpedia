-- Prove2me | Definitions.hex_68.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationEqOrConjOfUnderMaximalRealSubfieldEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationEqOrConjOfUnderMaximalRealSubfieldEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:41:11.227205+00:00
-- url     : https://prove2.me/theorems/6836f35d-3143-5bd0-95b5-072f00ef684a
-- title:
--   Valuation Eq Or Conj Of Under Maximal Real Subfield Eq
-- statement:
--   Definitions and structural lemmas for Valuation Eq Or Conj Of Under Maximal Real Subfield Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationEqOrConjOfUnderMaximalRealSubfieldEq.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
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
namespace GlobalTheory.BCT
end GlobalTheory.BCT


