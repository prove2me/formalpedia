-- Prove2me | Definitions.hex_8f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompLinearAutLocallyConstantCompactSupportMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompLinearAutLocallyConstantCompactSupportMatrix
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:33:18.090003+00:00
-- url     : https://prove2.me/theorems/8f7d51c2-8371-5a53-a5e9-952c76e28f95
-- title:
--   Comp Linear Aut Locally Constant Compact Support Matrix
-- statement:
--   Definitions and structural lemmas for Comp Linear Aut Locally Constant Compact Support Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompLinearAutLocallyConstantCompactSupportMatrix.lean

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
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
namespace GlobalTheory.LeviDesc
end GlobalTheory.LeviDesc


