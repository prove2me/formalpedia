-- Prove2me | solution 2 for LefebvreLemmas.geo_sum_card_fixed_points_perm
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:50:10.75248+00:00
-- url     : https://prove2.me/submissions/6a1441e9-7d64-4f87-8424-6f42848ffd67

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 0 < n) :
    ∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter (fun i => σ i = i)).card = n.factorial := by
  classical
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n)) (Fin n)
  have h1 : Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n))) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨Quotient.mk _ ⟨0, hn⟩, ?_⟩
    rintro ⟨x⟩
    apply Quotient.sound
    change x ∈ MulAction.orbit (Equiv.Perm (Fin n)) (⟨0, hn⟩ : Fin n)
    exact MulAction.mem_orbit_iff.mpr (MulAction.exists_smul_eq _ _ _)
  rw [h1, one_mul, Fintype.card_perm, Fintype.card_fin] at hB
  rw [← hB]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight
    (fun x => by simp [MulAction.mem_fixedBy, Equiv.Perm.smul_def]))
