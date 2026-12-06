-- Prove2me | solution 1 for GlobalTheory.T.norm_embedding_entry_definiteUnitaryRationalPoint_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:47:09.494699+00:00
-- url     : https://prove2.me/submissions/319e989e-31fa-4339-b70d-1ec1fa05d7cf

import Mathlib
import Definitions.hex_d4.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEmbeddingEntryDefiniteUnitaryRationalPointLe
import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRange
import Definitions.hex_18.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEmbeddingEntryDefiniteUnitaryRationalPointLeStatement
import Theorems.hex_50.hex_8e.Thm_GlobalTheory_BCT_FinPart_norm_emb_entry_le_one
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (γ : UE E n) (τ : E →+* ℂ) (i j : Fin n), ‖τ ((γ : GL (Fin n) E).val i j)‖ ≤ 1 := by
  first | exact @GlobalTheory.BCT.FinPart.norm_emb_entry_le_one | exact GlobalTheory.BCT.FinPart.norm_emb_entry_le_one | (intros; apply GlobalTheory.BCT.FinPart.norm_emb_entry_le_one <;> assumption)
end _root_.GlobalTheory.T
