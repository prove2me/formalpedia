-- Prove2me | solution 1 for GlobalTheory.T.blockUpperTimesUnipotent_mul_blockDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:21:50.515482+00:00
-- url     : https://prove2.me/submissions/411e67b4-33fd-4854-a8d4-c9309483c9ee

import Mathlib
import Definitions.hex_e4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonal
import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DgMatOne
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonalStatement
import Theorems.hex_e1.hex_84.Thm_GlobalTheory_BCT_CtLevel_blk_mul_dgM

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
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b n : ℕ) (h : a + b = n) (w : Pl E)
    (m k : GLw a w × GLw b w) (X : Matrix (Fin a) (Fin b) (w.adicCompletion E)),
    blk h w (k * m) X = dgM h w k * blk h w m X ∧
      blk h w (m * k) X = blk h w m (k.1.val * X * (k.2⁻¹).val) * dgM h w k := by
  first | exact @GlobalTheory.BCT.CtLevel.blk_mul_dgM | exact GlobalTheory.BCT.CtLevel.blk_mul_dgM | (intros; apply GlobalTheory.BCT.CtLevel.blk_mul_dgM <;> assumption)
