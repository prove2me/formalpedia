-- Prove2me | Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:34:47.017145+00:00
-- url     : https://prove2.me/theorems/2c7bdf52-92b8-48d9-b1b9-119587c8cdc6
-- title:
--   Fock First Action Matrix Unit Eq
-- statement:
--   Definitions and structural lemmas for Fock First Action Matrix Unit Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm
namespace GlobalTheory.CompactHarm
variable {m k l : ℕ}
def zVar (m k l : ℕ) : Fin k × Fin m → Ix m 0 × Ix k l := fun w => (.inl w.2, .inl w.1)
def yVar' (m k l : ℕ) : Fin l × Fin m → Ix m 0 × Ix k l := fun w => (.inl w.2, .inr w.1.rev)
end GlobalTheory.CompactHarm


