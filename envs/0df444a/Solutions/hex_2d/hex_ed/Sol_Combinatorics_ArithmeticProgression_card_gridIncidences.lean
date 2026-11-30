-- Prove2me | solution 1 for Combinatorics.ArithmeticProgression.card_gridIncidences
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:51.171199+00:00
-- url     : https://prove2.me/submissions/860530c1-effb-4a6a-b0e4-13d521c3725c

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber
attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression
namespace Combinatorics.ArithmeticProgression
theorem _root_.solution (m n D : ℕ) (A : Finset ℕ) :
    #(gridIncidences m n D A) =
      ∑ p ∈ grids m n D, #(indicesIn m A p) := by
  classical
  simp only [gridIncidences, indicesIn, Finset.card_eq_sum_ones]
  rw [Finset.sum_filter, Finset.sum_product]
  simp_rw [Finset.sum_filter]
end Combinatorics.ArithmeticProgression
