-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryReducedLetters_mem_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:16:54.395977+00:00
-- url     : https://prove2.me/submissions/e0b01cb3-bfd5-4c90-9aa5-a4f74c98cfff

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_ba.hex_fb.Thm_MarshallHall_GeneralGrushko_binaryReducedLetters_ne_one

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (x : G ∗ H)
    {a : Sum G H} (ha : a ∈ binaryReducedLetters (G := G) (H := H) x) :
    a ≠ Sum.inl 1 ∧ a ≠ Sum.inr 1 := by
  constructor <;> intro h
  · exact binaryReducedLetters_ne_one (G := G) (H := H) x a ha (Or.inl h)
  · exact binaryReducedLetters_ne_one (G := G) (H := H) x a ha (Or.inr h)
end MarshallHall.GeneralGrushko
