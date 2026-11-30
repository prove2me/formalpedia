-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.partialPrefix_terminal_IPT_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:38:12.007993+00:00
-- url     : https://prove2.me/submissions/00ab2966-54a8-4d50-8efb-c45da3b2833e

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_54.hex_4e.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_memW0
public import Theorems.hex_d1.hex_54.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_nonneg
public import Theorems.hex_8b.hex_a8.Thm_Auto_aux_inductPositiveTerms_partialTerm_weighted_seminorm_bound
public import Theorems.hex_c0.hex_f8.Thm_Auto_aux_inductPositiveTerms_gaussianWeight_prefix_le
public import Theorems.hex_ac.hex_db.Thm_Auto_aux_inductPositiveTerms_tensorSquareExtension_finset_sum
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg
public import Theorems.hex_df.hex_13.Thm_Auto_aux_kernelSequenceSeminorm_finset_sum_le
public import Theorems.hex_d4.hex_a9.Thm_Auto_positivityM_memW0
public import Theorems.hex_6d.hex_59.Thm_Auto_sigmaMultiplier_memW0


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
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {C : ℝ}
    (hC : 1 ≤ C)
    (hIPT : InductPositiveTerms n (k + 1) C (by omega) (by omega) hC)
    (γ : GeometricParameters n) (hγ : γ.k = k)
    (i : Fin γ.k) (ι : MultiplierIndex γ)
    (w : aux_GaussianDominationWitness γ (by simpa [hγ] using hkn) i ι
      C_gaussianDominationCombined)
    (N : ℕ) :
    kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (fun x => ∑ r ∈ Finset.range N,
          gaussianPartialTerm γ i ι w C_gaussianDominationCombined r j x)
        (sigmaMultiplier γ ι i j)) ≤
      ENNReal.ofReal
        (C_inductPositiveTermsImplyIncreaseData * C *
          Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
          (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ) *
          Real.rpow (geometricDelta γ : ℝ)
            (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))) := by
  classical
  let P : ℕ → KernelSequence (γ.k + 1) := fun r j =>
    tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (gaussianPartialTerm γ i ι w C_gaussianDominationCombined r j)
      (sigmaMultiplier γ ι i j)
  let a : ℝ := 2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2)
  let D : ℝ := Real.rpow (geometricDelta γ : ℝ) a
  let H : ℝ := (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ)
  let L : ℝ := Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2))
  let B : ℝ := C_inductPositiveTermsImplyIncreaseData * C * L * H * D
  let W : (Fin 2 → ℕ) → ℝ := fun q =>
    aux_gaussianDominationWeight q *
      (1 + (aux_natPairWeight q : ℝ)) ^ (2 : ℕ)
  have hP (r : ℕ) : MemKernelSequence (γ.k + 1) (P r) := by
    intro j
    dsimp [P]
    exact positivityM_memW0 n (γ.k + 1) (by omega) (by omega) (Fin.last γ.k)
      (gaussianPartialTerm γ i ι w C_gaussianDominationCombined r j)
      (gaussianPartialTerm_memW0 γ i ι w C_gaussianDominationCombined
        (by norm_num [C_gaussianDominationCombined]) r j)
      (gaussianPartialTerm_nonneg γ i ι w C_gaussianDominationCombined
        (by norm_num [C_gaussianDominationCombined]) r j)
      (sigmaMultiplier γ ι i j) (sigmaMultiplier_memW0 γ ι i j)
  have hrewrite :
      (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (fun x => ∑ r ∈ Finset.range N,
          gaussianPartialTerm γ i ι w C_gaussianDominationCombined r j x)
        (sigmaMultiplier γ ι i j)) =
      fun j y => ∑ r ∈ Finset.range N, P r j y := by
    funext j y
    exact congrFun
      (tensorSquareExtension_finset_sum (k := γ.k) (Finset.range N)
        (fun r j => gaussianPartialTerm γ i ι w
          C_gaussianDominationCombined r j)
        (sigmaMultiplier γ ι i) j) y
  have hB : 0 ≤ B := by
    dsimp [B, L, H, D]
    apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · apply mul_nonneg
          · exact (aux_C_inductPositiveTermsImplyIncreaseData_pos).le
          · exact (by linarith : 0 ≤ C)
        · exact Real.rpow_nonneg (by norm_num) _
      · positivity
    · exact Real.rpow_nonneg (by positivity) _
  have hW (q : Fin 2 → ℕ) : 0 ≤ W q := by
    dsimp [W]
    exact mul_nonneg (aux_gaussianDominationWeight_nonneg q) (sq_nonneg _)
  have hterm (r : ℕ) :
      kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega) (P r) ≤
        ENNReal.ofReal
          (B * W (finTwoNatEnum r) / (2 : ℝ) ^ (10 : ℕ)) := by
    dsimp [P, B, W, L, H, D, a]
    exact partialTerm_weighted_seminorm_bound hk hkn hC hIPT γ hγ i ι w r
  have hprefix := gaussianWeight_prefix_le N
  rw [hrewrite]
  calc
    kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
        (fun j y => ∑ r ∈ Finset.range N, P r j y) ≤
      ∑ r ∈ Finset.range N,
        kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega) (P r) :=
      aux_kernelSequenceSeminorm_finset_sum_le (by omega) (by omega)
        (Finset.range N) P (fun r _ => hP r)
    _ ≤ ∑ r ∈ Finset.range N,
        ENNReal.ofReal (B * W (finTwoNatEnum r) / (2 : ℝ) ^ (10 : ℕ)) := by
      apply Finset.sum_le_sum
      intro r _
      exact hterm r
    _ = ENNReal.ofReal (∑ r ∈ Finset.range N,
        B * W (finTwoNatEnum r) / (2 : ℝ) ^ (10 : ℕ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro r _
      exact div_nonneg (mul_nonneg hB (hW _)) (by positivity)
    _ ≤ ENNReal.ofReal B := by
      apply ENNReal.ofReal_le_ofReal
      have hBdiv : 0 ≤ B / (2 : ℝ) ^ (10 : ℕ) :=
        div_nonneg hB (by positivity)
      calc
        (∑ r ∈ Finset.range N,
          B * W (finTwoNatEnum r) / (2 : ℝ) ^ (10 : ℕ)) =
            (B / (2 : ℝ) ^ (10 : ℕ)) *
              (∑ r ∈ Finset.range N, W (finTwoNatEnum r)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro r _
              ring
        _ ≤ (B / (2 : ℝ) ^ (10 : ℕ)) * (2 : ℝ) ^ (10 : ℕ) :=
          mul_le_mul_of_nonneg_left hprefix hBdiv
        _ = B := by norm_num
    _ = _ := by rfl
end Auto.aux_inductPositiveTerms
