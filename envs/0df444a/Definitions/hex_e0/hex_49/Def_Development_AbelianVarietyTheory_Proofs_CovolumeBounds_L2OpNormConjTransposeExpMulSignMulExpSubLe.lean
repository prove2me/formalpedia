-- Prove2me | Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- name    : Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:00:02.755878+00:00
-- url     : https://prove2.me/theorems/e049ba60-c566-41be-bcf1-ead613a9c187
-- title:
--   L2 Op Norm Conj Transpose Exp Mul Sign Mul Exp Sub Le
-- statement:
--   Definitions and structural lemmas for L2 Op Norm Conj Transpose Exp Mul Sign Mul Exp Sub Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace GlobalTheory
section OpNorm
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
end OpNorm
section LogDet
variable {n : Type*} [Fintype n] [DecidableEq n]
end LogDet
section Inertia
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
end Inertia
section Exp
open NormedSpace
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
end Exp
end GlobalTheory


