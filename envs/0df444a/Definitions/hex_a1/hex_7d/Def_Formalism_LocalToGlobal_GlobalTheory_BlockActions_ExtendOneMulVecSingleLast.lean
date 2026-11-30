-- Prove2me | Definitions.hex_a1.hex_7d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:11:03.033637+00:00
-- url     : https://prove2.me/theorems/a17d1033-ffdb-551c-8840-6a993b31f935
-- title:
--   Extend One Mul Vec Single Last
-- statement:
--   Definitions and structural lemmas for Extend One Mul Vec Single Last, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExtendOneMulVecSingleLast.lean

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Br
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
def blk1 (g : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (fromBlocks g 0 0 (1 : Matrix (Fin 1) (Fin 1) R)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
def inclusionAlt : Matrix (Fin (n + 1)) (Fin n) R := of fun a b => if a = Fin.castSucc b then 1 else 0
def extM {E : Type} [Field E] (φ : E →+* R) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (g : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  B.map φ * blk1 g * (B.map φ)⁻¹
end Formalism.L2.GlobalTheoryTheory.Br


