-- Prove2me | Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryLocalComponentToLocalUnitaryGro
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryLocalComponentToLocalUnitaryGro
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T12:43:43.93412+00:00
-- url     : https://prove2.me/theorems/2e39f2a1-6b31-5566-994d-d4110425426e
-- title:
--   Continuous Unitary Local Component To Local Unitary Gro
-- statement:
--   Definitions and structural lemmas for Continuous Unitary Local Component To Local Unitary Gro, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUnitaryLocalComponentToLocalUnitaryGro.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_fd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUnStatement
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


