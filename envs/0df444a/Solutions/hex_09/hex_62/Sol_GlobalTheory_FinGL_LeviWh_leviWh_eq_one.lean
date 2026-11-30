-- Prove2me | solution 1 for GlobalTheory.FinGL.LeviWh.leviWh_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:07:41.755134+00:00
-- url     : https://prove2.me/submissions/96caf6ee-de58-4d50-93cf-7e3648349c37

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColumnCharacterEigenSubmoduleNeBotStatement
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBotStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockTriVecMulEqSinglePredStatement
import Definitions.hex_61.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOneStatement
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCommonFixedLeOneOfCommutingHeckeStatement
import Definitions.hex_fd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOneStatement
import Definitions.hex_66.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeOne
import Definitions.hex_77.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerEqOneOfCuspidal
import Theorems.hex_a9.hex_4c.Thm_GlobalTheory_BlockDecompositionExistence_leviWh_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh
open Formalism.L2.DIV Module Matrix
variable {F : Type} [Field F] {r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {b : Fin r → ℕ}
namespace GlobalTheory.FinGL.LeviWh
theorem _root_.solution : ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (r : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : Fin r → ℕ)
    (σ : Representation ℂ (blockTri (κ := F) b) V), IsCuspDatum b σ → leviWh ψ b σ = 1 := by
  first
  | exact @_root_.GlobalTheory.BlockDecompositionExistence.leviWh_eq_one
  | exact _root_.GlobalTheory.BlockDecompositionExistence.leviWh_eq_one
  | (apply _root_.GlobalTheory.BlockDecompositionExistence.leviWh_eq_one <;> assumption)
  | (intros; apply _root_.GlobalTheory.BlockDecompositionExistence.leviWh_eq_one <;> assumption)
  | (intros; apply @_root_.GlobalTheory.BlockDecompositionExistence.leviWh_eq_one <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.BlockDecompositionExistence.leviWh_eq_one ..)
end GlobalTheory.FinGL.LeviWh
