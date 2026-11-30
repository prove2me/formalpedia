-- Prove2me | solution 1 for Auto.aux_mToKPoint_fst_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:47:13.509596+00:00
-- url     : https://prove2.me/submissions/0865dfb9-26a1-48a8-b193-9b5ad27a5c8a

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
theorem _root_.solution (d : ℕ) (z : RealVector (d + 1) × ℝ)
    (p : RealVector d) :
    (mToKPoint (d + 1) (by omega) z p).1 (Fin.last d) =
      z.1 (Fin.last d) + z.2 - coordinateSum p := by
  have hlast : lastIndex (d + 1) (by omega) = Fin.last d := Fin.ext rfl
  simp [mToKPoint, hlast]
end Auto
