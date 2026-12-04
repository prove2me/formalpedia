-- Prove2me | Definitions.hex_b7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaSignMultiplicative
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaSignMultiplicative
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:41.589116+00:00
-- url     : https://prove2.me/theorems/b7c531ee-47af-5755-9eba-d56962fe428b
-- title:
--   Kappa Sign Multiplicative
-- statement:
--   Definitions and structural lemmas for Kappa Sign Multiplicative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaSignMultiplicative.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_37.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetChangeOfBasesStatement
import Definitions.hex_83.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAevalOrthogonalRangeUnitarySelfReciprocalStatement
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetNeZeroOfKerOrthStatement
import Definitions.hex_8c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryConjMapsKerAevalBasisAndGramStatement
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
namespace GlobalTheory.KapSignMul
variable {K : Type} [Field K]
end GlobalTheory.KapSignMul
namespace GlobalTheory.KapSignMul
variable {K : Type} [Field K]
end GlobalTheory.KapSignMul


