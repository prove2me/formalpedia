-- Prove2me | solution 1 for Auto.aux_mToKPoint_fst_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:49:59.77678+00:00
-- url     : https://prove2.me/submissions/ad6d2255-a989-438e-8bc0-98f8056b9100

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
theorem _root_.solution (d : ℕ) (a : Fin d)
    (z : RealVector (d + 1) × ℝ) (p : RealVector d) :
    (mToKPoint (d + 1) (by omega) z p).1 a.castSucc =
      z.1 a.castSucc + p a := by
  have hlast : lastIndex (d + 1) (by omega) = Fin.last d := Fin.ext rfl
  have hne : a.castSucc ≠ Fin.last d := Fin.ne_last_of_lt a.castSucc_lt_last
  simp [mToKPoint, hlast, hne]
end Auto
