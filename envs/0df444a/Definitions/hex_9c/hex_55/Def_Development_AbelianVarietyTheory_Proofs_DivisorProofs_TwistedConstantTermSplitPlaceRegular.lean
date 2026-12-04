-- Prove2me | Definitions.hex_9c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConstantTermSplitPlaceRegular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConstantTermSplitPlaceRegular
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:05.261406+00:00
-- url     : https://prove2.me/theorems/9c55a42c-85b7-55df-9903-10dc497434d7
-- title:
--   Twisted Constant Term Split Place Regular
-- statement:
--   Definitions and structural lemmas for Twisted Constant Term Split Place Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConstantTermSplitPlaceRegular.lean

import Mathlib
import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DgMatOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.CtLevel
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.BCT.CtReg
end GlobalTheory.BCT.CtReg


