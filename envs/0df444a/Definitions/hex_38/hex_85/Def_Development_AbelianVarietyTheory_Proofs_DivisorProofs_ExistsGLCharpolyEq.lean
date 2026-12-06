-- Prove2me | Definitions.hex_38.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGLCharpolyEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGLCharpolyEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:50:48.988497+00:00
-- url     : https://prove2.me/theorems/388553cd-48bd-5017-95cb-f49fc3c40edc
-- title:
--   Exists GLCharpoly Eq
-- statement:
--   Definitions and structural lemmas for Exists GLCharpoly Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGLCharpolyEq.lean

import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionEll
end GlobalTheory.CompanionEll


