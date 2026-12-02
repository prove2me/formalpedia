-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.factorWordProd_binaryRunTags
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:15:38.499768+00:00
-- url     : https://prove2.me/submissions/e1b7ef7c-39f7-41ce-a3b7-af9143e22966

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Theorems.hex_94.hex_7f.Thm_MarshallHall_GeneralGrushko_binaryRuns_flatten
import Theorems.hex_98.hex_12.Thm_MarshallHall_GeneralGrushko_factorWordProd_eq_prod
import Theorems.hex_bf.hex_4d.Thm_P2M_MarshallHall_GeneralGrushko_separatedMap_binaryRunTag__19bffd154ff4
import Theorems.hex_7c.hex_a9.Thm_MarshallHall_GeneralGrushko_factorWordProd_flatten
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
theorem _root_.solution (u : List (Sum G H)) :
    factorWordProd (G := G) (H := H) (binaryRunTags u) =
      factorWordProd (G := G) (H := H) u := by
  conv_rhs => rw [← binaryRuns_flatten (G := G) (H := H) u]
  rw [factorWordProd_flatten]
  conv_lhs => rw [binaryRunTags, factorWordProd_eq_prod]
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro v hv
  simpa only [Function.comp_apply] using separatedMap_binaryRunTag' hv
end MarshallHall.GeneralGrushko
