-- Prove2me | solution 1 for Auto.inductPositiveTerms_implies_increaseData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:47:05.612762+00:00
-- url     : https://prove2.me/submissions/d9d813e7-f6ae-481b-b403-d52f0664b3a1

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_73.hex_bc.Thm_Auto_aux_increaseDataKernel_memKernelSequence
public import Theorems.hex_c9.hex_80.Thm_Auto_aux_inductPositiveTerms_increaseBase_memW0
public import Theorems.hex_3a.hex_ac.Thm_Auto_aux_inductPositiveTerms_increaseBase_nonneg
public import Theorems.hex_54.hex_4e.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_memW0
public import Theorems.hex_d1.hex_54.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_nonneg
public import Theorems.hex_10.hex_24.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_summable
public import Theorems.hex_e6.hex_6e.Thm_Auto_aux_inductPositiveTerms_increaseBase_le_tsum_gaussianPartialTerm
public import Theorems.hex_d7.hex_80.Thm_Auto_aux_inductPositiveTerms_increaseDataKernel_eq_tensorSquareExtension
public import Theorems.hex_3b.hex_db.Thm_Auto_aux_inductPositiveTerms_partialPrefix_terminal_IPT_bound
public import Theorems.hex_37.hex_d5.Thm_Auto_aux_inductPositiveTerms_kernelSequenceSeminorm_tensorSquareExtension_le_of_base_majorant
public import Theorems.hex_2b.hex_ee.Thm_Auto_gaussianDominationCombined
public import Theorems.hex_6d.hex_59.Thm_Auto_sigmaMultiplier_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution
    {n k : ℕ} {C : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C) :
    InductPositiveTerms n (k + 1) C (by omega) (by omega) hC →
      IncreaseData n k (C * C_inductPositiveTermsImplyIncreaseData) hk hkn
        (one_le_mul_of_one_le_of_one_le hC
          aux_one_le_C_inductPositiveTermsImplyIncreaseData) := by
  intro hIPT γ hγ i ι
  let hγn : γ.k ≤ n - 1 := by simpa [hγ] using hkn
  change MemKernelSequence (γ.k + 1) (aux_increaseDataKernel γ hγn i ι) ∧
    kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
      (aux_increaseDataKernel γ hγn i ι) ≤
      ENNReal.ofReal
        ((C * C_inductPositiveTermsImplyIncreaseData) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
          (1 + (ι.1.1.natAbs : ℝ)) ^ 2 *
          Real.rpow (geometricDelta γ : ℝ)
            (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2)))
  constructor
  · exact aux_increaseDataKernel_memKernelSequence γ hγn i ι
  · rcases gaussianDominationCombined γ hγn i ι with ⟨w⟩
    have hγkn : γ.k + 1 ≤ n := by
      have hn : 1 ≤ n := γ.one_le_k.trans (hγn.trans (Nat.sub_le _ _))
      exact (Nat.le_sub_iff_add_le hn).mp hγn
    have hM (j : ℤ) : MemW0 (aux_inductPositiveTerms.increaseBase γ hγn i ι j) :=
      aux_inductPositiveTerms.increaseBase_memW0 γ hγn i ι j
    have hM_nonneg (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
        0 ≤ aux_inductPositiveTerms.increaseBase γ hγn i ι j x :=
      aux_inductPositiveTerms.increaseBase_nonneg γ hγn i ι j x
    have hG (N : ℕ) (j : ℤ) :
        MemW0 (aux_inductPositiveTerms.gaussianPartialTerm γ i ι w
          C_gaussianDominationCombined N j) :=
      aux_inductPositiveTerms.gaussianPartialTerm_memW0 γ i ι w
        C_gaussianDominationCombined
        (by norm_num [C_gaussianDominationCombined]) N j
    have hG_nonneg (N : ℕ) (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
        0 ≤ aux_inductPositiveTerms.gaussianPartialTerm γ i ι w
          C_gaussianDominationCombined N j x :=
      aux_inductPositiveTerms.gaussianPartialTerm_nonneg γ i ι w
        C_gaussianDominationCombined
        (by norm_num [C_gaussianDominationCombined]) N j x
    have hG_sum (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
        Summable (fun N => aux_inductPositiveTerms.gaussianPartialTerm γ i ι w
          C_gaussianDominationCombined N j x) :=
      aux_inductPositiveTerms.gaussianPartialTerm_summable γ i ι w
        C_gaussianDominationCombined j x
    have hM_le (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
        aux_inductPositiveTerms.increaseBase γ hγn i ι j x ≤
          ∑' N, aux_inductPositiveTerms.gaussianPartialTerm γ i ι w
            C_gaussianDominationCombined N j x := by
      simpa using
        (aux_inductPositiveTerms.increaseBase_le_tsum_gaussianPartialTerm γ i ι w j x)
    have hphi (j : ℤ) : MemW0 (sigmaMultiplier γ ι i j) :=
      sigmaMultiplier_memW0 γ ι i j
    have hpartial (N : ℕ) :
        kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
          (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
            (fun x => ∑ r ∈ Finset.range N,
              aux_inductPositiveTerms.gaussianPartialTerm γ i ι w
                C_gaussianDominationCombined r j x)
            (sigmaMultiplier γ ι i j)) ≤
          ENNReal.ofReal
            (C_inductPositiveTermsImplyIncreaseData * C *
              Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
              (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ) *
              Real.rpow (geometricDelta γ : ℝ)
                (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))) := by
      exact aux_inductPositiveTerms.partialPrefix_terminal_IPT_bound
        hk hkn hC hIPT γ hγ i ι w N
    have hmain :=
      aux_inductPositiveTerms.kernelSequenceSeminorm_tensorSquareExtension_le_of_base_majorant
      (n := n) (k := γ.k) γ.one_le_k hγkn
      (aux_inductPositiveTerms.increaseBase γ hγn i ι)
      (fun N j => aux_inductPositiveTerms.gaussianPartialTerm γ i ι w
        C_gaussianDominationCombined N j)
      (sigmaMultiplier γ ι i)
      (ENNReal.ofReal
        (C_inductPositiveTermsImplyIncreaseData * C *
          Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
          (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ) *
          Real.rpow (geometricDelta γ : ℝ)
            (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))))
      hM hM_nonneg hG hG_nonneg hG_sum hM_le hphi hpartial
    have hkernel : aux_increaseDataKernel γ hγn i ι =
        fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
          (aux_inductPositiveTerms.increaseBase γ hγn i ι j) (sigmaMultiplier γ ι i j) := by
      funext j
      exact aux_inductPositiveTerms.increaseDataKernel_eq_tensorSquareExtension γ hγn i ι j
    rw [hkernel]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmain
end Auto
