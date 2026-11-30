-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCS_coordinateSum_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:41.977819+00:00
-- url     : https://prove2.me/submissions/4e7e7094-a9d2-4c1e-92a8-42221d19a83f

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
theorem _root_.solution (k : ℕ)
    (x : RealVector (k + 1 + 1 - (k + 1))) :
    coordinateSum x = x ⟨0, by omega⟩ := by
  let i0 : Fin (k + 1 + 1 - (k + 1)) := ⟨0, by omega⟩
  let instUnique : Unique (Fin (k + 1 + 1 - (k + 1))) :=
    { default := i0
      uniq := by
        intro i
        apply Fin.ext
        omega }
  let : Unique (Fin (k + 1 + 1 - (k + 1))) := instUnique
  unfold coordinateSum
  rw [Finset.univ_unique]
  simp only [Finset.sum_singleton]
  exact (congrArg x (instUnique.uniq i0)).symm
end Auto
