-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_null_binary_run
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:16:14.242644+00:00
-- url     : https://prove2.me/submissions/07ebac1d-0bda-40fc-987a-88c42777fdcb

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Theorems.hex_d3.hex_69.Thm_MarshallHall_GeneralGrushko_binaryRunTags_chain
import Theorems.hex_13.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordProd_binaryRunTags
import Theorems.hex_23.hex_23.Thm_P2M_MarshallHall_GeneralGrushko_binaryRunTag__ne_one_of_factorWordProd_ne_one_8ec09444d564
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_f1.hex_f6.Thm_MarshallHall_GeneralGrushko_factorWordProd_ne_one_of_reduced
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (u : List (Sum G H))
    (hu : u ≠ []) (hprod : factorWordProd (G := G) (H := H) u = 1) :
    ∃ v ∈ binaryRuns (G := G) (H := H) u,
      factorWordProd (G := G) (H := H) v = 1 := by
  by_contra h
  have hnon : ∀ v ∈ binaryRuns (G := G) (H := H) u,
      factorWordProd (G := G) (H := H) v ≠ 1 := by
    intro v hv hzero
    exact h ⟨v, hv, hzero⟩
  have htags_ne : ∀ a ∈ binaryRunTags (G := G) (H := H) u,
      a ≠ Sum.inl 1 ∧ a ≠ Sum.inr 1 := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact binaryRunTag'_ne_one_of_factorWordProd_ne_one hv (hnon v hv)
  have hruns : binaryRuns (G := G) (H := H) u ≠ [] := by
    intro hruns
    apply hu
    simpa [binaryRuns] using hruns
  have htags : binaryRunTags (G := G) (H := H) u ≠ [] := by
    simpa [binaryRunTags, hruns]
  have hne : factorWordProd (G := G) (H := H)
      (binaryRunTags (G := G) (H := H) u) ≠ 1 :=
    factorWordProd_ne_one_of_reduced htags_ne
      (binaryRunTags_chain (G := G) (H := H) u) htags
  apply hne
  rw [factorWordProd_binaryRunTags, hprod]
end MarshallHall.GeneralGrushko
