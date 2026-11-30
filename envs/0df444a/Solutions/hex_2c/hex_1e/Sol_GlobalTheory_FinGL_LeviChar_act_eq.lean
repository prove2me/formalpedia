-- Prove2me | solution 1 for GlobalTheory.FinGL.LeviChar.act_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:42:35.02413+00:00
-- url     : https://prove2.me/submissions/ae22e60c-362a-4d24-8d4e-1467478f6c5b

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDiagActEq
import Definitions.hex_0a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingSelfIrreducibleAlgClos
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsStandardUnipotentRadicalBijOnNilradicalStatement
import Definitions.hex_6d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveExtendZeroOfSumUnipotentRadical
import Definitions.hex_10.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterOfProductStatement
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularPrimitiveCharacters
import Theorems.hex_7d.hex_b2.Thm_GlobalTheory_FinGL_LeviChar_diagHom_apply
import Theorems.hex_86.hex_32.Thm_GlobalTheory_FinGL_IsCuspDatum_exists_blockDiag_act_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI Formalism.L2.DIV GlobalTheory.FinGL
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviChar
variable {F : Type} [Field F] {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.FinGL.LeviChar
theorem _root_.solution {b : Fin r → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin r) (he : ∀ x y, b (e x) = b (e y) ↔ x.1 = y.1)
    {σ : Representation ℂ (blockTri (κ := F) b) V} (hσ : IsCuspDatum b σ) (p : blockTri (κ := F) b)
    (x : ∀ a, GL (Fin (d a)) F) (hx : ∀ a i j, (x a : Matrix (Fin (d a)) (Fin (d a)) F) i j =
      ((p : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) (e ⟨a, i⟩) (e ⟨a, j⟩)) :
    σ p = σ (diagHom b e he x) := by
  obtain ⟨m, hm, hm'⟩ := IsCuspDatum.exists_blockDiag_act_eq F r V b σ hσ p
  rw [← hm]
  congr 1
  apply Subtype.ext
  apply Units.ext
  ext i j
  obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨c, j⟩, rfl⟩ := e.surjective j
  rw [hm', diagHom_apply]
  by_cases hac : a = c
  · subst hac
    rw [Matrix.blockDiagonal'_apply_eq, if_pos ((he ⟨a, i⟩ ⟨a, j⟩).2 rfl), hx]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hac, if_neg (fun h => hac ((he _ _).1 h))]
end GlobalTheory.FinGL.LeviChar
