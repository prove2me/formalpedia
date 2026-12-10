-- Prove2me | Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedDenominatorDefiniteUnitaryConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedDenominatorDefiniteUnitaryConjugate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T13:16:50.102041+00:00
-- url     : https://prove2.me/theorems/0288a815-ab61-52de-b69b-ebc142a2c2ea
-- title:
--   Exists Bounded Denominator Definite Unitary Conjugate
-- statement:
--   Definitions and structural lemmas for Exists Bounded Denominator Definite Unitary Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedDenominatorDefiniteUnitaryConjugate.lean

import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRange
import Definitions.hex_91.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactDefiniteUnitaryRestrictedProduct
import Definitions.hex_fd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDenominatorCompactFiniteAdeles
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
namespace GlobalTheory.BCT.StabDenom
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.BCT.StabDenom


