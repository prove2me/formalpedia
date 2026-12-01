-- Prove2me | solution 1 for KKP.balanced_part_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:49:30.434275+00:00
-- url     : https://prove2.me/submissions/adf39563-dedf-4d8b-8a7e-b9ac31812d8b

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Theorems.hex_2d.hex_19.Thm_KKP_sum_zero_coordinate

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) :
    (∑ a : Fin s, if a.val = 0 then (s : ℝ) - 1 else -1) = 0 := by
  have heq (a : Fin s) :
      (if a.val = 0 then (s : ℝ) - 1 else -1) =
        (if a.val = 0 then (s : ℝ) else 0) - 1 := by split_ifs <;> ring
  simp_rw [heq]
  rw [Finset.sum_sub_distrib, sum_zero_coordinate s hs]
  simp
end KKP
