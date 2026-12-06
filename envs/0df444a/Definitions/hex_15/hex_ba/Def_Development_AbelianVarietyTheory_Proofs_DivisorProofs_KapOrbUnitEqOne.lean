-- Prove2me | Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KapOrbUnitEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KapOrbUnitEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:18:36.275171+00:00
-- url     : https://prove2.me/theorems/15ba6377-d76c-5853-b95a-29cfd106b4ff
-- title:
--   Kap Orb Unit Eq One
-- statement:
--   Definitions and structural lemmas for Kap Orb Unit Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KapOrbUnitEqOne.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralUnitIndicatorEventuallyOneClassStatement
import Definitions.hex_35.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyExistsIntegralCharpolySplitPlaceStatement
import Definitions.hex_1c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralElementCharPolyNonsplitStatement
import Definitions.hex_b5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjSameSeparableCharpolySplitPlaceStatement
import Definitions.hex_6f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyUnitaryConjOfSameEllipticCharpolyInertStatement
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
namespace GlobalTheory.UnitOrbCount
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.UnitOrbCount
namespace GlobalTheory.UnitOrbCount
end GlobalTheory.UnitOrbCount


