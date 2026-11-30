-- Prove2me | solution 2 for Auto.aux_succAbove_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:47:29.39735+00:00
-- url     : https://prove2.me/submissions/d6a850dd-a11b-433e-abf9-bcd9c86fc9e9

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (i : Fin (d + 2))
    (hi : i ≠ Fin.last (d + 1)) :
    i.succAbove (Fin.last d) = Fin.last (d + 1) := by
  have hilt : i.1 < d + 1 := by
    by_contra h
    have hge : d + 1 ≤ i.1 := Nat.le_of_not_gt h
    have hle : i.1 ≤ d + 1 := Nat.le_of_lt_succ i.2
    apply hi
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  have hnot : ¬ (Fin.last d).castSucc < i := by
    intro h
    have hlt : d < i.1 := by
      change d < i.1 at h
      exact h
    omega
  rw [Fin.succAbove_of_le_castSucc]
  · rfl
  · exact le_of_not_gt hnot
end Auto
