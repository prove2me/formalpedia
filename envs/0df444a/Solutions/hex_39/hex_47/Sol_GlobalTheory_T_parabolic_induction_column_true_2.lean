-- Prove2me | solution 2 for GlobalTheory.T.parabolic_induction_column_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:58:49.635798+00:00
-- url     : https://prove2.me/submissions/b4eb41a6-7ba7-4d9e-93a3-dc6834e2c56a

import Mathlib
import Definitions.hex_07.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnTrue
import Mathlib
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_73.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnTrueStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ), Nonempty ((parInd (colPart u v true) (colRep χ₁ χ₂ u v true)).Equiv
      (prod₂ (detRep (Fin u) χ₁) (detRep (Fin v) (χ₂ * absPow k (1 / 2))))) := by
  first | exact @GlobalTheory.SmGL.RowOneCell.colTwo_parInd_equiv_prod₂ | exact GlobalTheory.SmGL.RowOneCell.colTwo_parInd_equiv_prod₂ | (intros; apply GlobalTheory.SmGL.RowOneCell.colTwo_parInd_equiv_prod₂ <;> assumption)
end _root_.GlobalTheory.T
