-- Prove2me | Definitions.hex_3f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficients
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficients
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:06:55.4159+00:00
-- url     : https://prove2.me/theorems/3f6ccd22-9b1a-416f-b58d-a1aaa737b340
-- title:
--   Finite Type Vector Matrix Coefficients
-- statement:
--   Definitions and structural lemmas for Finite Type Vector Matrix Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeVectorMatrixCoefficients.lean

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
namespace GlobalTheory.LocFinIso
open scoped InnerProductSpace
end GlobalTheory.LocFinIso
namespace GlobalTheory.LocFinIso
open scoped InnerProductSpace
example (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (e : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    (Matrix.toEuclideanLin A e) i = ∑ j, A i j * e j := by
  simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
end GlobalTheory.LocFinIso
namespace GlobalTheory.LocFinIso
open scoped InnerProductSpace
end GlobalTheory.LocFinIso


