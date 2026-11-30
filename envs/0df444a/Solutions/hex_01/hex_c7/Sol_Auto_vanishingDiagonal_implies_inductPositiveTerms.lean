-- Prove2me | solution 1 for Auto.vanishingDiagonal_implies_inductPositiveTerms
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:36:06.658682+00:00
-- url     : https://prove2.me/submissions/693d1401-0340-4ca4-83f0-74220858e259

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_d2.hex_56.Thm_Auto_aux_sMultiplierTensorSquare_memDoubleSequence
public import Theorems.hex_7e.hex_b0.Thm_Auto_aux_sMultiplierTensorSquare_sandwich_eq
public import Theorems.hex_2a.hex_b1.Thm_Auto_aux_one_le_geometricDelta_rpow
public import Theorems.hex_a7.hex_86.Thm_Auto_aux_kernelSequenceSeminorm_le_sum_of_positive
public import Theorems.hex_df.hex_13.Thm_Auto_aux_kernelSequenceSeminorm_finset_sum_le
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_f4.hex_f5.Thm_Auto_kernelSequenceSeminorm_add_le
public import Theorems.hex_c8.hex_b5.Thm_Auto_sMultiplier_memW0
public import Theorems.hex_20.hex_f8.Thm_Auto_sandwichKernel_memKernelSequence
public import Theorems.hex_b9.hex_2d.Thm_Auto_telescopingTerms


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hC : 1 ≤ C) :
    VanishingDiagonal n k C hk hkn hC →
      InductPositiveTerms n k (C_vanishingDiagonalImpliesInductPositiveTerms k C) hk hkn
        (aux_one_le_C_vanishingDiagonalImpliesInductPositiveTerms k hC) := by
  intro hvanishing
  unfold VanishingDiagonal at hvanishing
  unfold InductPositiveTerms
  intro γ hγ i
  classical
  let D : ℝ := Real.rpow (geometricDelta γ : ℝ)
    (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1))
  have hD : 1 ≤ D := by
    dsimp [D]
    exact aux_one_le_geometricDelta_rpow hk hkn γ
  have hfactor : ∀ q j, ∃ f : ℝ → ℝ, MemW0 f ∧
      ∀ u v, aux_sMultiplierTensorSquare γ q j (u, v) = f u * f v := by
    intro q j
    refine ⟨sMultiplier γ q j, sMultiplier_memW0 γ q j, ?_⟩
    intro u v
    rfl
  have hHmem (q : Fin γ.k) :
      MemKernelSequence γ.k (sandwichKernel γ (hMultiplier γ) q) :=
    sandwichKernel_memKernelSequence γ (hMultiplier γ) (hMultiplier_memDoubleSequence γ) q
  have htel := telescopingTerms γ
  have htel_eq :
      (fun j => ∑ q, sandwichKernel γ (gaussianDifference γ) q j) =
        (fun j y => ∑ q, sandwichKernel γ (gaussianDifference γ) q j y) := by
    funext j y
    simp only [Finset.sum_apply]
  have hYmem (q : Fin γ.k) :
      MemKernelSequence γ.k (sandwichKernel γ (gaussianDifference γ) q) :=
    sandwichKernel_memKernelSequence γ (gaussianDifference γ) htel.1 q
  have hHsum_mem : MemKernelSequence γ.k
      (fun j y => ∑ q, sandwichKernel γ (hMultiplier γ) q j y) := by
    intro j
    apply aux_memW0_finset_sum Finset.univ
    intro q hq
    exact hHmem q j
  have hYsum_mem : MemKernelSequence γ.k
      (fun j y => ∑ q, sandwichKernel γ (gaussianDifference γ) q j y) := by
    intro j
    apply aux_memW0_finset_sum Finset.univ
    intro q hq
    exact hYmem q j
  have hsplit :
      (fun j y => ∑ q, sandwichKernel γ (aux_sMultiplierTensorSquare γ) q j y) =
        fun j y =>
          (∑ q, sandwichKernel γ (hMultiplier γ) q j y) +
            ∑ q, sandwichKernel γ (gaussianDifference γ) q j y := by
    funext j y
    simp_rw [aux_sMultiplierTensorSquare_sandwich_eq γ]
    rw [Finset.sum_add_distrib]
  have hHbound :
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (fun j y => ∑ q, sandwichKernel γ (hMultiplier γ) q j y) ≤
        ENNReal.ofReal ((γ.k : ℝ) * (C * D)) := by
    calc
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (fun j y => ∑ q, sandwichKernel γ (hMultiplier γ) q j y) ≤
          ∑ q, kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
            (sandwichKernel γ (hMultiplier γ) q) := by
            simpa using
              (aux_kernelSequenceSeminorm_finset_sum_le γ.one_le_k γ.k_le_n Finset.univ
                (fun q => sandwichKernel γ (hMultiplier γ) q)
                (by
                  intro q hq
                  exact hHmem q))
      _ ≤ ∑ q, ENNReal.ofReal (C * D) := by
        apply Finset.sum_le_sum
        intro q hq
        simpa [D] using hvanishing γ hγ q
      _ = ENNReal.ofReal ((γ.k : ℝ) * (C * D)) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (γ.k : ℝ))]
        norm_cast
        simp [nsmul_eq_mul]
  have hYbound :
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (fun j y => ∑ q, sandwichKernel γ (gaussianDifference γ) q j y) ≤
        ENNReal.ofReal (2 * D) := by
    calc
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (fun j y => ∑ q, sandwichKernel γ (gaussianDifference γ) q j y) ≤ 2 := by
            rw [← htel_eq]
            exact htel.2
      _ ≤ ENNReal.ofReal (2 * D) := by
        calc
          (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          _ ≤ ENNReal.ofReal (2 * D) := by
            apply ENNReal.ofReal_le_ofReal
            nlinarith
  have hsum_bound :
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (fun j y => ∑ q, sandwichKernel γ (hMultiplier γ) q j y) +
        kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (fun j y => ∑ q, sandwichKernel γ (gaussianDifference γ) q j y) ≤
        ENNReal.ofReal (((γ.k : ℝ) * C + 2) * D) := by
    calc
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (fun j y => ∑ q, sandwichKernel γ (hMultiplier γ) q j y) +
        kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (fun j y => ∑ q, sandwichKernel γ (gaussianDifference γ) q j y) ≤
          ENNReal.ofReal ((γ.k : ℝ) * (C * D)) + ENNReal.ofReal (2 * D) :=
        add_le_add hHbound hYbound
      _ ≤ ENNReal.ofReal (((γ.k : ℝ) * C + 2) * D) := by
        rw [← ENNReal.ofReal_add]
        · apply ENNReal.ofReal_le_ofReal
          ring_nf
          exact le_rfl
        · positivity
        · positivity
  calc
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (sandwichKernel γ (aux_sMultiplierTensorSquare γ) i) ≤
        kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (fun j y => ∑ q, sandwichKernel γ (aux_sMultiplierTensorSquare γ) q j y) :=
      aux_kernelSequenceSeminorm_le_sum_of_positive γ (aux_sMultiplierTensorSquare γ)
        (aux_sMultiplierTensorSquare_memDoubleSequence γ) hfactor i
    _ = kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (fun j y =>
          (∑ q, sandwichKernel γ (hMultiplier γ) q j y) +
            ∑ q, sandwichKernel γ (gaussianDifference γ) q j y) := by
        rw [hsplit]
    _ ≤ kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (fun j y => ∑ q, sandwichKernel γ (hMultiplier γ) q j y) +
        kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (fun j y => ∑ q, sandwichKernel γ (gaussianDifference γ) q j y) :=
      kernelSequenceSeminorm_add_le γ.one_le_k γ.k_le_n _ _ hHsum_mem hYsum_mem
    _ ≤ ENNReal.ofReal (((γ.k : ℝ) * C + 2) * D) := hsum_bound
    _ = ENNReal.ofReal
        (C_vanishingDiagonalImpliesInductPositiveTerms k C *
          Real.rpow (geometricDelta γ : ℝ)
            (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1))) := by
        simp [C_vanishingDiagonalImpliesInductPositiveTerms, D, hγ]
end Auto
