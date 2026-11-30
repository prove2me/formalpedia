-- Prove2me | solution 1 for GlobalTheory.GLm.OpenCell.good_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:05:39.56377+00:00
-- url     : https://prove2.me/submissions/8b49312b-e308-4433-b490-230bdce74344

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfUniUp
import Theorems.hex_b9.hex_2e.Thm_GlobalTheory_GLm_OpenCell_entN_lt
import Theorems.hex_5a.hex_bd.Thm_GlobalTheory_GLm_OpenCell_entN_fin
import Theorems.hex_ed.hex_96.Thm_GlobalTheory_GLm_OpenCell_entN_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OpenCell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a)
include hσ
namespace GlobalTheory.GLm.OpenCell
theorem _root_.solution (x : Gn g (a + b)) :
    (IsUniUp (x : Mt g (a + b)) ∧ InPar a (((pm g σ)⁻¹ * x * pm g σ : Gn g (a + b)) : Mt g (a + b))) ↔
      Good b (x : Mt g (a + b)) := by
  refine and_congr_right fun _ => ⟨fun h i j hi hj hj' => ?_, fun h i j hj hi => ?_⟩
  · have h1 := h ⟨a + i, by omega⟩ ⟨j - b, by omega⟩ (by show j - b < a; omega) (by show a ≤ a + i; omega)
    rw [← entN_lt (((pm g σ)⁻¹ * x * pm g σ : Gn g (a + b)) : Mt g (a + b)), entN_conj hσ x (by omega) (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left, show b + (j - b) = j by omega] at h1
    exact h1
  · have hi' := i.2
    rw [← entN_fin (((pm g σ)⁻¹ * x * pm g σ : Gn g (a + b)) : Mt g (a + b)), entN_conj hσ x i.2 j.2, if_neg (by omega), if_pos hj]
    exact h _ _ (by omega) (by omega) (by omega)
end GlobalTheory.GLm.OpenCell
