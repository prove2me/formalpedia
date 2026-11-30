-- Prove2me | solution 1 for GlobalTheory.padic_ringHom_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:07:43.876603+00:00
-- url     : https://prove2.me/submissions/89518f0f-038d-4941-8fde-fe63f41b1936

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_1d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomFromPadicUniqueOfSepStatement
import Definitions.hex_7e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomUniqueAdicComplete
import Theorems.hex_b3.hex_36.Thm_GlobalTheory_eq_zero_of_infinitely_p_divisible
import Theorems.hex_67.hex_70.Thm_GlobalTheory_T_ring_hom_from_padic_unique_of_sep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], (∀ f : ℤ_[p] →+* O, f = padicToO p O) ∧ ∀ (h : ℕ) (f : ℤ_[p] →+* Matrix (Fin h) (Fin h) O) (c : ℤ_[p]), f c = padicToO p O c • (1 : Matrix (Fin h) (Fin h) O) := by
  intro p _ O _ _ _
  refine ⟨fun f => GlobalTheory.T.ring_hom_from_padic_unique_of_sep p O (eq_zero_of_infinitely_p_divisible p O) f _, fun h f c => ?_⟩
  have hsep : ∀ x : Matrix (Fin h) (Fin h) O,
      (∀ n : ℕ, ∃ y : Matrix (Fin h) (Fin h) O, x = ((p : ℕ) : Matrix (Fin h) (Fin h) O) ^ n * y) → x = 0 := by
    intro x hx
    ext i j
    apply eq_zero_of_infinitely_p_divisible p O
    intro n
    obtain ⟨y, hy⟩ := hx n
    refine ⟨y i j, ?_⟩
    rw [hy, ← Nat.cast_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  have := GlobalTheory.T.ring_hom_from_padic_unique_of_sep p (Matrix (Fin h) (Fin h) O) hsep f
    ((algebraMap O (Matrix (Fin h) (Fin h) O)).comp (padicToO p O))
  rw [this, RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
end GlobalTheory
