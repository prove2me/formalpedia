-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.genProd_fib_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:12.747814+00:00
-- url     : https://prove2.me/submissions/c34a11f9-3b45-4409-8d78-415c97c9ff99

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
import Theorems.hex_95.hex_08.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_insert
import Theorems.hex_6a.hex_a6.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_empty
import Theorems.hex_e9.hex_ba.Thm_GlobalTheory_TorsionForm_StrNConj_wedge_ne_zero
import Theorems.hex_b5.hex_ff.Thm_GlobalTheory_TorsionForm_StrNConj_join_insert_right
import Theorems.hex_78.hex_9b.Thm_GlobalTheory_TorsionForm_StrNConj_fibMat_natAdd_castAdd
import Theorems.hex_53.hex_dd.Thm_GlobalTheory_TorsionForm_StrNConj_natAdd_lt_of_mem_join
import Theorems.hex_7c.hex_ed.Thm_GlobalTheory_ExtFunctor_genProd_empty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.StrNConj
variable {n g : ℕ}
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution (a : Matrix (Fin g) (Fin g) ℂ) (J : Finset (Fin g)) :
    ∀ T : Finset (Fin (n + n + g)), genProd (fibMat n a) (join ∅ J) T ≠ 0 →
      ∀ s : Fin (n + n), Fin.castAdd g s ∉ T := by
  induction J using Finset.induction_on_min with
  | empty =>
    intro T h s hs
    have hT : T ≠ ∅ := by rintro rfl; simp at hs
    have : join (∅ : Finset (Fin (n + n))) (∅ : Finset (Fin g)) = ∅ := by simp [join]
    rw [this, genProd_empty] at h
    exact h (by simp [Pi.single_apply, hT])
  | insert j J hj ih =>
    intro T h s hs
    rw [join_insert_right, genProd_insert _ _ _ (natAdd_lt_of_mem_join j J hj), Finset.sum_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    have hw := wedge_ne_zero (right_ne_zero_of_mul hk)
    have hφ := left_ne_zero_of_mul hk
    induction k using Fin.addCases with
    | left t => exact hφ (fibMat_natAdd_castAdd a j t)
    | right l =>
      refine ih _ hw.2 s ?_
      rw [Finset.mem_erase]
      refine ⟨?_, hs⟩
      simp [Fin.ext_iff]
      omega
end GlobalTheory.TorsionForm.StrNConj
