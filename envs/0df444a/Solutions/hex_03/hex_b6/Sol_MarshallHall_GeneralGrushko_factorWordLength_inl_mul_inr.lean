-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.factorWordLength_inl_mul_inr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:27.10013+00:00
-- url     : https://prove2.me/submissions/f6841a89-4a6c-481b-a0bf-9d36e3818625

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_44.hex_a0.Thm_MarshallHall_GeneralGrushko_factorWordLength_factorWordProd_eq_of_reduced
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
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
theorem _root_.solution (g : G) (h : H)
    (hg : g ≠ 1) (hh : h ≠ 1) :
    factorWordLength (inl g * inr h) = 2 := by
  have hne : ∀ a ∈ ([Sum.inl g, Sum.inr h] : List (Sum G H)),
      a ≠ Sum.inl 1 ∧ a ≠ Sum.inr 1 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨by simp [hg], by simp⟩
    · exact ⟨by simp, by simp [hh]⟩
  have hchain : ([Sum.inl g, Sum.inr h] : List (Sum G H)).IsChain
      (fun a b => binarySumIndex (G := G) (H := H) a ≠
        binarySumIndex (G := G) (H := H) b) := by
    simp
  have hlen := factorWordLength_factorWordProd_eq_of_reduced
    (G := G) (H := H) hne hchain
  simpa [factorWordProd, separatedMap] using hlen
end MarshallHall.GeneralGrushko
