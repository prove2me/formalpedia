-- Prove2me | solution 1 for Auto.aux_positivityConcatVector_apply_inl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:12:30.065901+00:00
-- url     : https://prove2.me/submissions/2beb8f42-203a-4091-b232-cd4eed14fff5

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
theorem _root_.solution (n m : ℕ) (hmn : m ≤ n)
    (c : RealVector m) (t : RealVector (n - m)) (s : Fin m) :
    concatVector n m hmn c t (aux_concatIndexEquiv n m hmn (Sum.inl s)) = c s := by
  have hE : aux_concatIndexEquiv n m hmn (Sum.inl s) = ⟨s.1, by omega⟩ := by
    apply Fin.ext
    simp [aux_concatIndexEquiv]
  rw [hE]
  simp [concatVector]
end Auto
