-- Prove2me | solution 1 for P2M_MarshallHall_GeneralGrushko_binaryRunTag__ne_one_of_factorWordProd_ne_one_8ec09444d564
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:15:08.016839+00:00
-- url     : https://prove2.me/submissions/597065bd-aef6-467c-98e9-93db280d4926

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Theorems.hex_bf.hex_4d.Thm_P2M_MarshallHall_GeneralGrushko_separatedMap_binaryRunTag__19bffd154ff4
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
theorem _root_.solution
    {v : List (Sum G H)} {u : List (Sum G H)}
    (hv : v ∈ binaryRuns (G := G) (H := H) u)
    (hprod : factorWordProd (G := G) (H := H) v ≠ 1) :
    binaryRunTag' (G := G) (H := H) v ≠ Sum.inl 1 ∧
      binaryRunTag' (G := G) (H := H) v ≠ Sum.inr 1 := by
  have hs := separatedMap_binaryRunTag' (G := G) (H := H) hv
  constructor
  · intro htag
    apply hprod
    rw [← hs, htag]
    simp [separatedMap]
  · intro htag
    apply hprod
    rw [← hs, htag]
    simp [separatedMap]
end MarshallHall.GeneralGrushko
