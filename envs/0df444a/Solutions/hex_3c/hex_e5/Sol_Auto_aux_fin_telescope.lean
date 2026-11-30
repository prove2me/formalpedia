-- Prove2me | solution 1 for Auto.aux_fin_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:37:01.656132+00:00
-- url     : https://prove2.me/submissions/71050c88-c5da-4113-b7ee-eb0ebadff5fb

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_99.hex_73.Thm_Auto_aux_product_telescope
public import Theorems.hex_d8.hex_80.Thm_Auto_aux_prod_filter_lt
public import Theorems.hex_a4.hex_60.Thm_Auto_aux_prod_filter_gt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {k : ℕ} (a b : Fin k → ℝ) :
    (∑ i : Fin k,
      (∏ m ∈ Finset.univ.filter (fun m => m < i), b m) * (a i - b i) *
        ∏ m ∈ Finset.univ.filter (fun m => i < m), a m) =
      (∏ m, a m) - ∏ m, b m := by
  classical
  let A : ℕ → ℝ := fun m => if hm : m < k then a ⟨m, hm⟩ else 0
  let B : ℕ → ℝ := fun m => if hm : m < k then b ⟨m, hm⟩ else 0
  have hA (m : ℕ) (hm : m < k) : A m = a ⟨m, hm⟩ := by simp [A, hm]
  have hB (m : ℕ) (hm : m < k) : B m = b ⟨m, hm⟩ := by simp [B, hm]
  have hsum :
      (∑ i : Fin k,
        (∏ m ∈ Finset.univ.filter (fun m => m < i), b m) * (a i - b i) *
          ∏ m ∈ Finset.univ.filter (fun m => i < m), a m) =
      ∑ i ∈ Finset.range k,
        (∏ m ∈ Finset.range i, B m) * (A i - B i) *
          ∏ m ∈ Finset.Ico (i + 1) k, A m := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    let fi : Fin k := ⟨i, Finset.mem_range.mp hi⟩
    simp only [dif_pos (Finset.mem_range.mp hi)]
    rw [aux_prod_filter_lt b B hB fi, aux_prod_filter_gt a A hA fi]
    simp [A, B, fi, Finset.mem_range.mp hi]
  calc
    (∑ i : Fin k,
        (∏ m ∈ Finset.univ.filter (fun m => m < i), b m) * (a i - b i) *
          ∏ m ∈ Finset.univ.filter (fun m => i < m), a m) =
        ∑ i ∈ Finset.range k,
          (∏ m ∈ Finset.range i, B m) * (A i - B i) *
            ∏ m ∈ Finset.Ico (i + 1) k, A m := hsum
    _ = (∏ m ∈ Finset.range k, A m) - ∏ m ∈ Finset.range k, B m :=
      aux_product_telescope A B k
    _ = (∏ m, a m) - ∏ m, b m := by
      congr 1
      · rw [Finset.prod_fin_eq_prod_range a]
        apply Finset.prod_congr rfl
        intro m hm
        simp [A, Finset.mem_range.mp hm]
      · rw [Finset.prod_fin_eq_prod_range b]
        apply Finset.prod_congr rfl
        intro m hm
        simp [B, Finset.mem_range.mp hm]
end Auto
