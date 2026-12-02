-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.factorWordLength_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:58:53.768429+00:00
-- url     : https://prove2.me/submissions/886d8fcf-4682-4266-9627-296cb2f99d35

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Theorems.hex_e5.hex_01.Thm_MarshallHall_GeneralGrushko_factorWordProd_append
import Theorems.hex_6e.hex_d3.Thm_MarshallHall_GeneralGrushko_factorWordLength_spec
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl


attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff

set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (x y : G ∗ H) :
    factorWordLength (x * y) ≤ factorWordLength x + factorWordLength y := by
  classical
  obtain ⟨u, hu, hux⟩ := factorWordLength_spec x
  obtain ⟨v, hv, hvy⟩ := factorWordLength_spec y
  have huv : factorWordRepresented (x * y) (u.length + v.length) := by
    refine ⟨u ++ v, by simp [hu, hv], ?_⟩
    rw [factorWordProd_append, hux, hvy]
  have hle := Nat.find_min' (factorWordRepresented_exists (x * y)) huv
  rw [← hu, ← hv]
  exact hle
end MarshallHall.GeneralGrushko
