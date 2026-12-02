-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.word_length_factor_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:21:59.788841+00:00
-- url     : https://prove2.me/submissions/230790b1-e8df-45a5-9da1-392475d13c53

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_04.hex_b5.Thm_MarshallHall_GeneralGrushko_word_rcons_of_factor_mul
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
theorem _root_.solution {b : Bool}
    (a : binaryFamily G H b)
    (x : binaryIndexedProduct (G := G) (H := H)) :
    (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
        (Monoid.CoprodI.of a * x)).toList.length =
      if a * (Monoid.CoprodI.Word.equivPair b
          (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x)).head = 1 then
        (Monoid.CoprodI.Word.equivPair b
          (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x)).tail.toList.length
      else
        (Monoid.CoprodI.Word.equivPair b
          (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x)).tail.toList.length + 1 := by
  rw [word_rcons_of_factor_mul]
  by_cases h : a * (Monoid.CoprodI.Word.equivPair b
      (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x)).head = 1
  · simp [Monoid.CoprodI.Word.rcons, h]
  · simp [Monoid.CoprodI.Word.rcons, h, Monoid.CoprodI.Word.cons]
end MarshallHall.GeneralGrushko
