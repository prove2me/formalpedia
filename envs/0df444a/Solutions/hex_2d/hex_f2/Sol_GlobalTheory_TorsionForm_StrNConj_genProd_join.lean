-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.genProd_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:04:14.271934+00:00
-- url     : https://prove2.me/submissions/a57ed608-75b2-4eec-9f2d-4d9596c1c80e

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
import Theorems.hex_95.hex_08.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_insert
import Theorems.hex_9b.hex_82.Thm_GlobalTheory_TorsionForm_StrNConj_mem_join
import Theorems.hex_79.hex_a5.Thm_GlobalTheory_TorsionForm_StrNConj_castAdd_mem_join
import Theorems.hex_f1.hex_8d.Thm_GlobalTheory_TorsionForm_StrNConj_join_insert_left
import Theorems.hex_d9.hex_56.Thm_GlobalTheory_TorsionForm_StrNConj_join_erase_left
import Theorems.hex_77.hex_dd.Thm_GlobalTheory_TorsionForm_StrNConj_fibMat_castAdd
import Theorems.hex_11.hex_ee.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_fib_support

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
theorem _root_.solution (a : Matrix (Fin g) (Fin g) ℂ) (S' : Finset (Fin (n + n))) (J : Finset (Fin g)) :
    ∀ (S : Finset (Fin (n + n))) (I : Finset (Fin g)), genProd (fibMat n a) (join S' J) (join S I) =
      if S' = S then genProd (fibMat n a) (join ∅ J) (join ∅ I) else 0 := by
  induction S' using Finset.induction_on_min with
  | empty =>
    intro S I
    split_ifs with h
    · subst h; rfl
    · by_contra hne
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr (Ne.symm h)
      exact genProd_fib_support a J _ hne s ((castAdd_mem_join S I s).mpr hs)
  | insert s S' hs ih =>
    intro S I
    have hlt : ∀ x ∈ join S' J, Fin.castAdd g s < x := by
      intro x hx
      rw [mem_join] at hx
      rcases hx with ⟨t, ht, rfl⟩ | ⟨l, -, rfl⟩
      · have := Fin.lt_iff_val_lt_val.mp (hs t ht)
        rw [Fin.lt_iff_val_lt_val]; simp only [Fin.val_castAdd]; omega
      · have := s.isLt
        rw [Fin.lt_iff_val_lt_val]; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
    rw [join_insert_left, genProd_insert _ _ _ hlt]
    have hsum : ∑ k, fibMat n a (Fin.castAdd g s) k • wedge k (genProd (fibMat n a) (join S' J)) =
        wedge (Fin.castAdd g s) (genProd (fibMat n a) (join S' J)) := by
      simp [fibMat_castAdd]
    rw [hsum]
    have hsS' : s ∉ S' := fun h => lt_irrefl _ (hs s h)
    by_cases hsS : s ∈ S
    · have hmem : Fin.castAdd g s ∈ join S I := (castAdd_mem_join _ _ _).mpr hsS
      simp only [wedge, hmem, if_true]
      rw [join_erase_left, ih]
      have hiff : (insert s S' = S) ↔ (S' = S.erase s) :=
        ⟨fun h => h ▸ (Finset.erase_insert hsS').symm, fun h => h ▸ Finset.insert_erase hsS⟩
      by_cases he : S' = S.erase s
      · rw [if_pos he, if_pos (hiff.mpr he)]
        have hsg : sgn (Fin.castAdd g s) (join S I) = 1 := by
          unfold sgn
          have hf : (join S I).filter (· < Fin.castAdd g s) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
            intro hx
            rw [mem_join] at hx
            rcases hx with ⟨t, ht, rfl⟩ | ⟨l, -, rfl⟩
            · by_cases hts : t = s
              · rw [hts]
              · have htS' : t ∈ S' := by rw [he]; exact Finset.mem_erase.mpr ⟨hts, ht⟩
                have := Fin.lt_iff_val_lt_val.mp (hs t htS')
                rw [Fin.le_iff_val_le_val]; simp only [Fin.val_castAdd]; omega
            · have := s.isLt
              rw [Fin.le_iff_val_le_val]; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
          rw [hf]; simp
        rw [hsg, one_mul]
      · rw [if_neg he, if_neg (fun h => he (hiff.mp h)), mul_zero]
    · have hmem : Fin.castAdd g s ∉ join S I := fun h => hsS ((castAdd_mem_join _ _ _).mp h)
      simp only [wedge, hmem, if_false]
      rw [if_neg]
      rintro rfl
      exact hsS (Finset.mem_insert_self _ _)
end GlobalTheory.TorsionForm.StrNConj
