-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:11:55.448533+00:00
-- url     : https://prove2.me/submissions/a1ed8572-1428-4b6d-b8a6-74a1a50fda61

import Definitions.hex_11.hex_28.Def_RelatedSchedFPTAS796_Main_Lattice

set_option autoImplicit false

open RelatedSchedFPTAS796.Main Pointwise

theorem solution {d : ℕ} (A : Set (Fin d → ℤ)) (Λ : AddSubgroup (Fin d → ℤ))
    (hΛ : Λ.FiniteIndex) :
    Nat.card (modL Λ A) = Nat.card (modL (symHat Λ A) A) * Nat.card (symZ Λ A) := by
  let S := modL Λ A
  let H := symZ Λ A
  have hStable : S + (H : Set ((Fin d → ℤ) ⧸ Λ)) = S := by
    ext x
    constructor
    · rintro ⟨s, hs, h, hh, rfl⟩
      have he : h +ᵥ S = S := AddAction.mem_stabilizer_iff.mp hh
      change s + h ∈ S
      rw [← he, add_comm]
      exact ⟨s, hs, rfl⟩
    · intro hx
      exact ⟨x, hx, 0, H.zero_mem, add_zero x⟩
  let q := (QuotientAddGroup.mk' H).comp (QuotientAddGroup.mk' Λ)
  have hsurj : Function.Surjective q :=
    (QuotientAddGroup.mk_surjective (s := H)).comp (QuotientAddGroup.mk_surjective (s := Λ))
  have hk : symHat Λ A = q.ker := by
    ext x
    change (QuotientAddGroup.mk' Λ) x ∈ H ↔ (QuotientAddGroup.mk' H) ((QuotientAddGroup.mk' Λ) x) = 0
    exact (QuotientAddGroup.eq_zero_iff _).symm
  let e := (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective q hsurj)
  have himg : e '' modL (symHat Λ A) A = (QuotientAddGroup.mk : _ → _ ⧸ H) '' S := by
    change e '' (QuotientAddGroup.mk '' A) = QuotientAddGroup.mk '' (QuotientAddGroup.mk '' A)
    simp only [Set.image_image]
    congr 1
  have hpre : QuotientAddGroup.mk ⁻¹' ((QuotientAddGroup.mk : _ → _ ⧸ H) '' S) = S := by
    rw [QuotientAddGroup.preimage_image_mk_eq_add, hStable]
  calc
    Nat.card S = Nat.card ((QuotientAddGroup.mk : _ → _ ⧸ H) ⁻¹'
        ((QuotientAddGroup.mk : _ → _ ⧸ H) '' S)) := by rw [hpre]
    _ = Nat.card H * Nat.card ((QuotientAddGroup.mk : _ → _ ⧸ H) '' S) := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H _)
    _ = Nat.card (modL (symHat Λ A) A) * Nat.card H := by
      rw [← himg, ← Nat.card_congr (Equiv.Set.image _ _ e.injective), mul_comm]
