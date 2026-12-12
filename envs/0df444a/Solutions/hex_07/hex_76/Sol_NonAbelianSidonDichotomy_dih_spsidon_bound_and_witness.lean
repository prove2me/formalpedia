-- Prove2me | solution 1 for NonAbelianSidonDichotomy.dih_spsidon_bound_and_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:47:07.622657+00:00
-- url     : https://prove2.me/submissions/34a109e1-0916-436a-87d9-541a20319b59

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_13.hex_15.Thm_NonAbelianSidonDichotomy_mul_right_cancel

open NonAbelianSidonDichotomy

theorem solution {H : Type} (Hops : AbGroupOps H) :
    (∀ (A : H × Bool → Prop), IsSPSidon (dihOps Hops) A →
      (∀ h1 h2, A (h1, false) → A (h2, false) → h1 = h2) ∧
      (∀ h1 h2, A (h1, true) → A (h2, true) → h1 = h2)) ∧
    (∀ h : H, Hops.mul h h ≠ Hops.one →
      IsSPSidon (dihOps Hops) (fun x => x = (h, false) ∨ x = (Hops.one, true))) := by
  constructor
  · intro A hSP
    constructor
    · intro h1 h2 ha hb
      have hcomm : (dihOps Hops).mul (h1, false) (h2, false) = (dihOps Hops).mul (h2, false) (h1, false) := by
        simp only [dihOps, Bool.false_eq_true, ↓reduceIte, Hops.mul_comm]
      exact congrArg Prod.fst (hSP _ _ _ _ ha hb hb ha hcomm).1
    · intro h1 h2 ha hb
      have hsq : (dihOps Hops).mul (h1, true) (h1, true) = (dihOps Hops).mul (h2, true) (h2, true) := by
        simp only [dihOps, ↓reduceIte, Bool.not_true, Hops.mul_inv]
      exact congrArg Prod.fst (hSP _ _ _ _ ha ha hb hb hsq).1
  · intro h hh2
    have hne : (h, false) ≠ (Hops.one, true) := by intro heq; cases heq
    have hnc : (dihOps Hops).mul (h, false) (Hops.one, true) ≠
               (dihOps Hops).mul (Hops.one, true) (h, false) := by
      intro heq
      simp only [dihOps, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Hops.mul_one, Hops.one_mul] at heq
      have h1 : h = Hops.inv h := congrArg Prod.fst heq
      have h2 : Hops.mul h h = Hops.one := by
        calc Hops.mul h h = Hops.mul h (Hops.inv h) := by rw [← h1]
          _ = Hops.one := Hops.mul_inv h
      exact hh2 h2
    have hsq : (dihOps Hops).mul (h, false) (h, false) ≠
               (dihOps Hops).mul (Hops.one, true) (Hops.one, true) := by
      intro heq
      simp only [dihOps, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Hops.mul_inv] at heq
      exact hh2 (congrArg Prod.fst heq)
    intro a b c d ha hb hc hd heq
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hne (mul_left_cancel (dihOps Hops) heq))
    · exact False.elim (hne (mul_right_cancel (dihOps Hops) heq))
    · exact False.elim (hsq heq)
    · exact False.elim (hne (mul_left_cancel (dihOps Hops) heq).symm)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hnc heq)
    · exact False.elim (hne (mul_right_cancel (dihOps Hops) heq))
    · exact False.elim (hne (mul_right_cancel (dihOps Hops) heq).symm)
    · exact False.elim (hnc heq.symm)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hne (mul_left_cancel (dihOps Hops) heq))
    · exact False.elim (hsq heq.symm)
    · exact False.elim (hne (mul_right_cancel (dihOps Hops) heq).symm)
    · exact False.elim (hne (mul_left_cancel (dihOps Hops) heq).symm)
    · exact ⟨rfl, rfl⟩
