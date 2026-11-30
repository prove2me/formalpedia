-- Prove2me | solution 1 for GlobalTheory.GamMul.BlockId.dg_uni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:25:12.369398+00:00
-- url     : https://prove2.me/submissions/1456a91c-e43f-40ae-9f86-3e4107797fe0

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumSymmLt
import Definitions.hex_61.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixValuesUnipotentDiagonalStatement
import Definitions.hex_94.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentDetOneAndTrivialStatement
import Definitions.hex_73.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockConjUnipotentStatement
import Definitions.hex_1f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicBlockDecompositionEmbed
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_5b.Thm_GlobalTheory_GamMul_PutNest_main
import Theorems.hex_0a.hex_83.Thm_GlobalTheory_GamMul_put_lin_pack
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_8a.hex_33.Thm_GlobalTheory_T_block_matrix_values_unipotent_diagonal
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.BlockId
namespace GlobalTheory.GamMul.BlockId
theorem _root_.solution {R : Type} [CommRing R] (n m o₁ o₂ p q : ℕ) (hm : m ≤ n) (h1 : o₁ + p ≤ m) (h2 : o₂ + q ≤ m)
    (hd : o₁ + p ≤ o₂ ∨ o₂ + q ≤ o₁) (X : Matrix (Fin p) (Fin q) R) :
    dg n 0 (uni m o₁ o₂ X) = uni n o₁ o₂ X := by
  apply Units.ext
  obtain ⟨-, h2d, -⟩ := GlobalTheory.T.block_matrix_values_unipotent_diagonal R n 0 0 m m
  obtain ⟨h1u, -, -⟩ := GlobalTheory.T.block_matrix_values_unipotent_diagonal R m o₁ o₂ p q
  obtain ⟨h1u', -, -⟩ := GlobalTheory.T.block_matrix_values_unipotent_diagonal R n o₁ o₂ p q
  rw [(h2d _ (by omega)).1, (h1u X hd).1, (h1u' X hd).1]
  obtain ⟨hadd, -, -, -, -, -, -, -⟩ := put_lin_pack R n 0 0 m m
  have hn1 := (PutNest.main R n m 0 0 o₁ o₂ p q 0 0).1
  have he1 : put n 0 0 (1 : Matrix (Fin m) (Fin m) R) = eye R n 0 0 m := rfl
  rw [hadd, hn1 _ h1 h2, he1, zero_add, zero_add]
  abel
end GlobalTheory.GamMul.BlockId
