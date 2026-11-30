-- Prove2me | solution 1 for Auto.aux_mToKPoint_diagonalShift_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:08:10.241133+00:00
-- url     : https://prove2.me/submissions/f119bf87-e419-41fd-9940-accf8cb0a563

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_16.hex_5f.Thm_Auto_aux_mToKPoint_fst_last
public import Theorems.hex_59.hex_d3.Thm_Auto_aux_mToKPoint_snd_last
public import Theorems.hex_2b.hex_80.Thm_Auto_aux_mToKPoint_fst_castSucc
public import Theorems.hex_3c.hex_0b.Thm_Auto_aux_mToKPoint_snd_castSucc

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (z : RealVector (d + 1) × ℝ) (p : RealVector d) (q : ℝ) :
    aux_diagonalShift
      (mToKPoint (d + 1) (by omega) z p)
      (Fin.last d) q =
    mToKPoint (d + 1) (by omega) (z.1, z.2 - q) p := by
  apply Prod.ext <;> funext a
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · simp [aux_diagonalShift, aux_mToKPoint_fst_last]
      ring
    · have hne : a.castSucc ≠ Fin.last d := Fin.ne_last_of_lt a.castSucc_lt_last
      simp [aux_diagonalShift, hne, aux_mToKPoint_fst_castSucc]
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · simp [aux_diagonalShift, aux_mToKPoint_snd_last]
      ring
    · have hne : a.castSucc ≠ Fin.last d := Fin.ne_last_of_lt a.castSucc_lt_last
      simp [aux_diagonalShift, hne, aux_mToKPoint_snd_castSucc]
end Auto
