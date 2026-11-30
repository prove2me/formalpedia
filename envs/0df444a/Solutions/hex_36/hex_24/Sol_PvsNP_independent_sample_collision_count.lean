-- Prove2me | solution 1 for PvsNP.independent_sample_collision_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T20:15:11.923794+00:00
-- url     : https://prove2.me/submissions/5c241f01-be8c-4c52-99ad-2ba668d2df37

import Mathlib

set_option autoImplicit false

theorem solution {A : Type*} [Fintype A]
    (agree : A → Prop) [DecidablePred agree] (k : ℕ) :
    Fintype.card {x : Fin k → A // ∀ i, agree (x i)} =
      (Finset.univ.filter agree).card ^ k := by
  classical
  let e : {x : Fin k → A // ∀ i, agree (x i)} ≃
      (Fin k → {a // a ∈ Finset.univ.filter agree}) :=
    { toFun := fun x i => ⟨x.val i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.prop i⟩⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => (Finset.mem_filter.mp (x i).prop).2⟩
      left_inv := fun _ => rfl
      right_inv := by intro x; funext i; exact Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

#print axioms solution
