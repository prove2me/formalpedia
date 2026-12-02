-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.tupleFactorLength_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:12:31.512147+00:00
-- url     : https://prove2.me/submissions/7e6a5d85-38d9-4702-b1de-c89387caa5e7

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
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
theorem _root_.solution {n : ℕ} (x : Fin n → G ∗ H)
    (i : Fin n) :
    tupleFactorLength x =
      factorWordLength (x i) +
        ∑ k ∈ (Finset.univ.erase i), factorWordLength (x k) := by
  rw [tupleFactorLength]
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun k => factorWordLength (x k)) (Finset.mem_univ i)
  simpa [Finset.erase_eq, Nat.add_comm] using h.symm
end MarshallHall.GeneralGrushko
