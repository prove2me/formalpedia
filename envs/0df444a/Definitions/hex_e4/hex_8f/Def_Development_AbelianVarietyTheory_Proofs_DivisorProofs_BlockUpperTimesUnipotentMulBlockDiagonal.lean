-- Prove2me | Definitions.hex_e4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:40:11.433333+00:00
-- url     : https://prove2.me/theorems/e48f1ad1-5ec8-50d0-a50d-169d2aea2cf2
-- title:
--   Block Upper Times Unipotent Mul Block Diagonal
-- statement:
--   Definitions and structural lemmas for Block Upper Times Unipotent Mul Block Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUpperTimesUnipotentMulBlockDiagonal.lean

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
namespace GlobalTheory.BCT.CtLevel
end GlobalTheory.BCT.CtLevel


