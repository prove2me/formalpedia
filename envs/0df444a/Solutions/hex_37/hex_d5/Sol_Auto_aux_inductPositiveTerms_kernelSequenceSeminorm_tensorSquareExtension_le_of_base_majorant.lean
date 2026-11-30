-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.kernelSequenceSeminorm_tensorSquareExtension_le_of_base_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:45:12.361764+00:00
-- url     : https://prove2.me/submissions/32d6fad0-63a6-4ada-84dd-69535ae9132b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_7b.hex_ab.Thm_Auto_aux_kernelSequenceSeminorm_le_of_tendsto_eLpNorm
public import Theorems.hex_6d.hex_c0.Thm_Auto_aux_inductPositiveTerms_memW0Min
public import Theorems.hex_53.hex_75.Thm_Auto_aux_inductPositiveTerms_tendsto_eLpNorm_one_tensorSquareExtension_min_partialSum_sub
public import Theorems.hex_3b.hex_ca.Thm_Auto_aux_kernelSequenceSeminorm_tensorSquareExtension_last_mono
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_d4.hex_a9.Thm_Auto_positivityM_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (M : ℤ → MKernel k) (G : ℕ → ℤ → MKernel k)
    (phi : ℤ → ℝ → ℝ) (A : ℝ≥0∞)
    (hM : ∀ j, MemW0 (M j))
    (hM_nonneg : ∀ j x, 0 ≤ M j x)
    (hG : ∀ N j, MemW0 (G N j))
    (hG_nonneg : ∀ N j x, 0 ≤ G N j x)
    (hG_sum : ∀ j x, Summable (fun N => G N j x))
    (hM_le : ∀ j x, M j x ≤ ∑' N, G N j x)
    (hphi : ∀ j, MemW0 (phi j))
    (hpartial : ∀ N, kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (k + 1) (by omega) (Fin.last k)
        (fun x => ∑ r ∈ Finset.range N, G r j x) (phi j)) ≤ A) :
    kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (k + 1) (by omega) (Fin.last k)
        (M j) (phi j)) ≤ A := by
  let P : ℕ → KernelSequence (k + 1) := fun N j =>
    tensorSquareExtension (k + 1) (by omega) (Fin.last k)
      (fun x => min (M j x) (∑ r ∈ Finset.range N, G r j x)) (phi j)
  let T : KernelSequence (k + 1) := fun j =>
    tensorSquareExtension (k + 1) (by omega) (Fin.last k) (M j) (phi j)
  have hPbase (N : ℕ) (j : ℤ) : MemW0
      (fun x => min (M j x) (∑ r ∈ Finset.range N, G r j x)) := by
    apply memW0Min (hM j)
    apply aux_memW0_finset_sum
    intro r hr
    exact hG r j
  have hPbase_nonneg (N : ℕ) (j : ℤ) (x : RealVector k × RealVector k) :
      0 ≤ min (M j x) (∑ r ∈ Finset.range N, G r j x) := by
    apply le_min (hM_nonneg j x)
    apply Finset.sum_nonneg
    intro r hr
    exact hG_nonneg r j x
  have hP : ∀ N, MemKernelSequence (k + 1) (P N) := by
    intro N j
    dsimp [P]
    exact positivityM_memW0 n (k + 1) (by omega) (by omega) (Fin.last k)
      _ (hPbase N j) (hPbase_nonneg N j) _ (hphi j)
  have hT : MemKernelSequence (k + 1) T := by
    intro j
    dsimp [T]
    exact positivityM_memW0 n (k + 1) (by omega) (by omega) (Fin.last k)
      _ (hM j) (hM_nonneg j) _ (hphi j)
  have hbound : ∀ N, kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
      (P N) ≤ A := by
    intro N
    calc
      kernelSequenceSeminorm n (k + 1) (by omega) (by omega) (P N) ≤
          kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
            (fun j => tensorSquareExtension (k + 1) (by omega) (Fin.last k)
              (fun x => ∑ r ∈ Finset.range N, G r j x) (phi j)) := by
        dsimp [P]
        apply aux_kernelSequenceSeminorm_tensorSquareExtension_last_mono hk hkn
        · exact hPbase N
        · intro j
          apply aux_memW0_finset_sum
          intro r hr
          exact hG r j
        · exact hPbase_nonneg N
        · intro j x
          exact min_le_right _ _
        · exact hphi
      _ ≤ A := hpartial N
  have hconv : ∀ J : {J : ℕ // 0 < J}, Tendsto (fun N => eLpNorm
      (fun y => (∑ j ∈ Finset.range J.1, P N (j : ℤ) y) -
        ∑ j ∈ Finset.range J.1, T (j : ℤ) y) 1 volume) atTop (nhds 0) := by
    intro J
    exact tendsto_eLpNorm_one_tensorSquareExtension_min_partialSum_sub
      M G phi hM hM_nonneg hG hG_nonneg hG_sum hM_le hphi J
  have hfatou := aux_kernelSequenceSeminorm_le_of_tendsto_eLpNorm
    (n := n) (k := k + 1) (by omega) (by omega) T P A hT hP hbound hconv
  simpa only [T] using hfatou
end Auto.aux_inductPositiveTerms
