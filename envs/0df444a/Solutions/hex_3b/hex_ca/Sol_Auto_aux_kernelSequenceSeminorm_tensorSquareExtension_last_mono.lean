-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_tensorSquareExtension_last_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:11:52.863856+00:00
-- url     : https://prove2.me/submissions/99faece7-4660-41c3-8b7e-a3beef86d11b

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_cd.hex_61.Thm_Auto_aux_sandwich_prismForm_finset_sum
public import Theorems.hex_8d.hex_aa.Thm_Auto_aux_prismForm_tensorSquareExtension_last_mono
public import Theorems.hex_d4.hex_a9.Thm_Auto_positivityM_memW0
public import Theorems.hex_02.hex_d8.Thm_Auto_positivityM_nonnegative


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (M N : ℤ → MKernel k)
    (hM : ∀ j, MemW0 (M j)) (hN : ∀ j, MemW0 (N j))
    (hM_nonneg : ∀ j y, 0 ≤ M j y) (hMN : ∀ j y, M j y ≤ N j y)
    (phi : ℤ → ℝ → ℝ) (hphi : ∀ j, MemW0 (phi j)) :
    kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (k + 1) (by omega) (Fin.last k) (M j) (phi j)) ≤
    kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (k + 1) (by omega) (Fin.last k) (N j) (phi j)) := by
  classical
  have hP (j : ℤ) : MemW0
      (tensorSquareExtension (k + 1) (by omega) (Fin.last k) (M j) (phi j)) :=
    positivityM_memW0 n (k + 1) (by omega) (by omega) (Fin.last k)
      (M j) (hM j) (hM_nonneg j) (phi j) (hphi j)
  have hQ (j : ℤ) : MemW0
      (tensorSquareExtension (k + 1) (by omega) (Fin.last k) (N j) (phi j)) :=
    positivityM_memW0 n (k + 1) (by omega) (by omega) (Fin.last k)
      (N j) (hN j) (by
        intro y
        exact (hM_nonneg j y).trans (hMN j y)) (phi j) (hphi j)
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  apply le_iSup_of_le J
  apply le_iSup_of_le F
  let p : ℤ → ℝ := fun j => prismForm n (k + 1) (by omega) (by omega)
    (tensorSquareExtension (k + 1) (by omega) (Fin.last k) (M j) (phi j))
    (fun a => F.1 a)
  let q : ℤ → ℝ := fun j => prismForm n (k + 1) (by omega) (by omega)
    (tensorSquareExtension (k + 1) (by omega) (Fin.last k) (N j) (phi j))
    (fun a => F.1 a)
  have hlinP : prismForm n (k + 1) (by omega) (by omega)
      (fun y => ∑ j ∈ Finset.range J.1,
        tensorSquareExtension (k + 1) (by omega) (Fin.last k) (M (j : ℤ))
          (phi (j : ℤ)) y) (fun a => F.1 a) =
      ∑ j ∈ Finset.range J.1, p (j : ℤ) := by
    simpa [p] using
      (aux_sandwich_prismForm_finset_sum (n := n) (k := k + 1) (by omega) (by omega)
        (Finset.range J.1)
        (fun j : ℕ => tensorSquareExtension (k + 1) (by omega) (Fin.last k)
          (M (j : ℤ)) (phi (j : ℤ)))
        (by
          intro j _
          exact hP (j : ℤ)) F.1)
  have hlinQ : prismForm n (k + 1) (by omega) (by omega)
      (fun y => ∑ j ∈ Finset.range J.1,
        tensorSquareExtension (k + 1) (by omega) (Fin.last k) (N (j : ℤ))
          (phi (j : ℤ)) y) (fun a => F.1 a) =
      ∑ j ∈ Finset.range J.1, q (j : ℤ) := by
    simpa [q] using
      (aux_sandwich_prismForm_finset_sum (n := n) (k := k + 1) (by omega) (by omega)
        (Finset.range J.1)
        (fun j : ℕ => tensorSquareExtension (k + 1) (by omega) (Fin.last k)
          (N (j : ℤ)) (phi (j : ℤ)))
        (by
          intro j _
          exact hQ (j : ℤ)) F.1)
  have hp_nonneg (j : ℤ) : 0 ≤ p j := by
    dsimp [p]
    exact positivityM_nonnegative n (k + 1) (by omega) (by omega) (Fin.last k)
      (M j) (hM j) (hM_nonneg j) (phi j) (hphi j) F.1 F.2
  have hp_le_q (j : ℤ) : p j ≤ q j := by
    exact aux_prismForm_tensorSquareExtension_last_mono hk hkn
      (M j) (N j) (hM j) (hN j) (hM_nonneg j) (hMN j)
      (phi j) (hphi j) F.1 F.2
  have hsumP_nonneg : 0 ≤ ∑ j ∈ Finset.range J.1, p (j : ℤ) := by
    apply Finset.sum_nonneg
    intro j _
    exact hp_nonneg (j : ℤ)
  have hsumQ_nonneg : 0 ≤ ∑ j ∈ Finset.range J.1, q (j : ℤ) := by
    apply Finset.sum_nonneg
    intro j _
    exact (hp_nonneg (j : ℤ)).trans (hp_le_q (j : ℤ))
  have hsum_le : (∑ j ∈ Finset.range J.1, p (j : ℤ)) ≤
      ∑ j ∈ Finset.range J.1, q (j : ℤ) := by
    apply Finset.sum_le_sum
    intro j _
    exact hp_le_q (j : ℤ)
  change ENNReal.ofReal (min 1
      (Real.rpow (J.1 : ℝ) (-1 + 2 ^ (((k + 1 : ℕ) : ℤ) - (n : ℤ) + 1))) *
      |prismForm n (k + 1) (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J.1,
          tensorSquareExtension (k + 1) (by omega) (Fin.last k) (M (j : ℤ))
            (phi (j : ℤ)) y) (fun a => F.1 a)|) ≤
    ENNReal.ofReal (min 1
      (Real.rpow (J.1 : ℝ) (-1 + 2 ^ (((k + 1 : ℕ) : ℤ) - (n : ℤ) + 1))) *
      |prismForm n (k + 1) (by omega) (by omega)
        (fun y => ∑ j ∈ Finset.range J.1,
          tensorSquareExtension (k + 1) (by omega) (Fin.last k) (N (j : ℤ))
            (phi (j : ℤ)) y) (fun a => F.1 a)|)
  rw [hlinP, hlinQ, abs_of_nonneg hsumP_nonneg, abs_of_nonneg hsumQ_nonneg]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left hsum_le
    (le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _))
end Auto
