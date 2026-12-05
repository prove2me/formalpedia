-- Prove2me | solution 1 for GlobalTheory.T.parabolic_induction_column_true
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:21:29.176498+00:00
-- url     : https://prove2.me/submissions/3d4d2c5b-0872-4268-9e9b-74af5b5da71a

import Mathlib
import Definitions.hex_07.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnTrue
import Mathlib
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_73.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnTrueStatement
import Theorems.hex_9c.hex_61.Thm_P2M_GlobalTheory_SmGL_RowOneCell_colTwo_parInd_equiv_prod__5752e9f3a0e7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SmGL.RowOneCell Matrix
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ), Nonempty ((parInd (colPart u v true) (colRep χ₁ χ₂ u v true)).Equiv
      (prod₂ (detRep (Fin u) χ₁) (detRep (Fin v) (χ₂ * absPow k (1 / 2))))) := by
  first | exact @GlobalTheory.SmGL.RowOneCell.colTwo_parInd_equiv_prod₂ | exact GlobalTheory.SmGL.RowOneCell.colTwo_parInd_equiv_prod₂ | (intros; apply GlobalTheory.SmGL.RowOneCell.colTwo_parInd_equiv_prod₂ <;> assumption)
