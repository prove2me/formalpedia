-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSRawA_tail_independent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:42.523236+00:00
-- url     : https://prove2.me/submissions/f13bc485-8a49-4325-ada9-9b99ff7fe67c

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ)
    (y : RealVector (k + 1) × RealVector (k + 1)) (t : ℝ)
    (x z : RealVector (k + 1 + 1 - (k + 1))) :
    aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi F
      (y, (t, x)) =
    aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi F
      (y, (t, z)) := by
  unfold aux_singlyCancellativeCSRawA
  apply integral_congr_ae
  filter_upwards [] with r
  apply congrArg (fun q => phi (r - t) * q)
  unfold aux_singlyCancellativeAProduct
  apply Finset.prod_congr rfl
  intro h _
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  unfold prismPoint
  congr 1
  apply funext
  intro l
  let i0 : Fin (k + 1 + 1 - (k + 1)) := ⟨0, by omega⟩
  let l0 : Fin (k + 1 + 1 - (k + 1)) := ⟨0, by omega⟩
  have hi : i = i0 := Fin.ext (by omega)
  have hl : l = l0 := Fin.ext (by omega)
  subst i
  subst l
  let z0 : Fin (k + 1 + 1 - (k + 1) + 1) := ⟨0, by omega⟩
  have hindex : i0.succ.succAbove l0 = z0 := by
    apply Fin.ext
    simp [i0, l0, z0, Fin.succAbove]
  change (Fin.cons r x : RealVector (k + 1 + 1 - (k + 1) + 1))
      (i0.succ.succAbove l0) =
    (Fin.cons r z : RealVector (k + 1 + 1 - (k + 1) + 1))
      (i0.succ.succAbove l0)
  rw [hindex]
  simp [z0]
end Auto
