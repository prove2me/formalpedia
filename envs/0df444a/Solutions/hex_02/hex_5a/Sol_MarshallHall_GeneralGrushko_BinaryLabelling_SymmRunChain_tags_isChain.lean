-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.tags_isChain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:17:00.284014+00:00
-- url     : https://prove2.me/submissions/9e990300-1788-464d-b4e5-b51ab5fb02ff

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_45.hex_3c.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_pieceColors_isChain
import Theorems.hex_b6.hex_4b.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmRunTag_index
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
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))
namespace MarshallHall.GeneralGrushko.BinaryLabelling
namespace SymmRunChain
theorem _root_.solution
    {a b : Symmetrify V} (c : SymmRunChain L a b)
    (h : c.colors.IsChain (fun x y : Bool => x ≠ y)) :
    (c.pieces.map L.symmRunTag).IsChain
      (fun x y => binarySumIndex (G := G) (H := H) x ≠
        binarySumIndex (G := G) (H := H) y) := by
  rw [List.isChain_map]
  have hp := SymmRunChain.pieceColors_isChain L c h
  rw [List.isChain_map] at hp
  apply hp.imp
  intro r s hrs
  simpa only [symmRunTag_index] using hrs
end SymmRunChain
end MarshallHall.GeneralGrushko.BinaryLabelling
