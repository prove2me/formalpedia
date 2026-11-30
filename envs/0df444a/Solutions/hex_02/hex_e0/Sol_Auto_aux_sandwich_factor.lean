-- Prove2me | solution 1 for Auto.aux_sandwich_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:02:01.206417+00:00
-- url     : https://prove2.me/submissions/46f56900-4241-4310-a275-6e1521c5b0b5

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {k : ℕ} (i : Fin k) (a b c : Fin k → ℝ) :
    (∏ m, if m < i then a m else if i < m then b m else c m) =
      (∏ m ∈ Finset.univ.filter (fun m => m < i), a m) * c i *
        ∏ m ∈ Finset.univ.filter (fun m => i < m), b m := by
  classical
  rw [Finset.prod_filter, Finset.prod_filter]
  have hc : c i = ∏ m : Fin k, if m = i then c m else 1 := by simp
  rw [hc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro m hm
  by_cases hmi : m < i
  · have him : ¬ i < m := not_lt_of_ge hmi.le
    simp [hmi, him, ne_of_lt hmi]
  by_cases him : i < m
  · simp [hmi, him, ne_of_gt him]
  have hEq : m = i := by omega
  simp [hEq]
end Auto
