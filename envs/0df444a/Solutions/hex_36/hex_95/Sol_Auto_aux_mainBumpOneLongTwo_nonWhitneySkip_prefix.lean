-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongTwo_nonWhitneySkip_prefix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:03:58.058284+00:00
-- url     : https://prove2.me/submissions/b2020b6a-b88e-466b-81c6-71149682ef97

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_6b.hex_a5.Thm_Auto_aux_mainAuxOne_windowSchwartz_apply
public import Theorems.hex_56.hex_7e.Thm_Auto_aux_mainAuxOne_prefix_from_seminorm
public import Theorems.hex_b5.hex_18.Thm_Auto_aux_mainAuxOne_twistedAverage_window
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
public import Theorems.hex_23.hex_26.Thm_Auto_aToLambda_fin_sum
public import Theorems.hex_bf.hex_84.Thm_Auto_aux_twistedAverage_sub_of_memLp
public import Theorems.hex_8c.hex_ef.Thm_Auto_inductPositiveTermsReductionNonWhitneySkip


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (f : ReductionNormalizedTuple n) (N : ℕ) (hN : 0 < N) :
    ∑ j : Fin N,
      eLpNorm
        (fun x ↦ twistedAverageAtScale (a (2 * (j : ℤ))) (fun u ↦ phi0 u)
              (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale (a (2 * (j : ℤ) + 1)) (fun u ↦ phi1 u)
              (fun i y ↦ f.1 i y) x)
        2 volume ^ 2 ≤
      ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
        ENNReal.ofReal ((N : ℝ) ^ variationExponent n) := by
  classical
  let psi : Fin N → SchwartzMap ℝ ℝ := fun j =>
    aux_mainAuxOne_windowSchwartz phi0 (a (2 * (j : ℤ))) (ha (2 * (j : ℤ))).1 -
      aux_mainAuxOne_windowSchwartz phi1 (a (2 * (j : ℤ) + 1))
        (ha (2 * (j : ℤ) + 1)).1
  obtain ⟨F, hFnorm, hsum⟩ := aToLambda_fin_sum (n := n) (J := N) (by omega) psi f.1
  let Fnorm : NormalizedFunctionTuple n := ⟨F, by
    intro i
    convert (hFnorm i ((2 : ℝ≥0∞) ^ (i.val + min (n - i.val) 2))).trans
      (f.2 i) using 1; norm_num⟩
  let M : KernelSequence 1 := aux_nonWhitneySkipSequence phi0 phi1 a
  have hMbound : kernelSequenceSeminorm n 1 (by omega) (by omega) M ≤
      ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) := by
    dsimp [M]
    exact inductPositiveTermsReductionNonWhitneySkip hn a ha phi0 phi1 hpair
  have hprefix := aux_mainAuxOne_prefix_from_seminorm hn M
    (C_inductPositiveTermsReductionNonWhitneySkip n) hMbound N hN Fnorm
  have hleft :
      (∑ j : Fin N,
        eLpNorm
          (fun x ↦ twistedAverageAtScale (a (2 * (j : ℤ))) (fun u ↦ phi0 u)
                (fun i y ↦ f.1 i y) x -
              twistedAverageAtScale (a (2 * (j : ℤ) + 1)) (fun u ↦ phi1 u)
                (fun i y ↦ f.1 i y) x)
          2 volume ^ 2) =
      ∑ j : Fin N,
        eLpNorm (twistedAverage (psi j) (fun i x ↦ f.1 i x)) 2 volume ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [psi]
    change eLpNorm
        (fun x ↦ twistedAverageAtScale (a (2 * (j : ℤ))) (fun u ↦ phi0 u)
              (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale (a (2 * (j : ℤ) + 1)) (fun u ↦ phi1 u)
              (fun i y ↦ f.1 i y) x)
        2 volume ^ 2 =
      eLpNorm
        (twistedAverage
          ((fun x ↦ aux_mainAuxOne_windowSchwartz phi0 (a (2 * (j : ℤ)))
              (ha (2 * (j : ℤ))).1 x) -
            (fun x ↦ aux_mainAuxOne_windowSchwartz phi1 (a (2 * (j : ℤ) + 1))
              (ha (2 * (j : ℤ) + 1)).1 x))
          (fun i x ↦ f.1 i x)) 2 volume ^ 2
    rw [aux_twistedAverage_sub_of_memLp hn f.1
      (aux_mainAuxOne_windowSchwartz phi0 (a (2 * (j : ℤ))) (ha (2 * (j : ℤ))).1)
      (aux_mainAuxOne_windowSchwartz phi1 (a (2 * (j : ℤ) + 1))
        (ha (2 * (j : ℤ) + 1)).1)
      ((aux_mainAuxOne_windowSchwartz phi0 (a (2 * (j : ℤ)))
        (ha (2 * (j : ℤ))).1).memLp 2)
      ((aux_mainAuxOne_windowSchwartz phi1 (a (2 * (j : ℤ) + 1))
        (ha (2 * (j : ℤ) + 1)).1).memLp 2)]
    rw [aux_mainAuxOne_twistedAverage_window, aux_mainAuxOne_twistedAverage_window]
    rfl
  have hkernel :
      (fun y : RealVector 1 × RealVector 1 =>
        ∑ j : Fin N, psi j (y.1 0) * psi j (y.2 0)) =
      fun y => ∑ j ∈ Finset.range N, M (j : ℤ) y := by
    funext y
    let g : ℕ → ℝ := fun r => if hr : r < N then M (r : ℤ) y else 0
    calc
      (∑ j : Fin N, psi j (y.1 0) * psi j (y.2 0)) =
          ∑ r ∈ Finset.range N, g r := by
            rw [← Fin.sum_univ_eq_sum_range g N]
            apply Finset.sum_congr rfl
            intro j hj
            dsimp [g]
            rw [if_pos j.2]
            simp only [M, psi, aux_nonWhitneySkipSequence, aux_liftPlaneKernel,
              tensorSquare, sub_apply]
            have h0 (x : ℝ) := aux_mainAuxOne_windowSchwartz_apply phi0
              (a (2 * (j : ℤ))) (ha (2 * (j : ℤ))).1 x
            have h1 (x : ℝ) := aux_mainAuxOne_windowSchwartz_apply phi1
              (a (2 * (j : ℤ) + 1)) (ha (2 * (j : ℤ) + 1)).1 x
            rw [h0 (y.1 0), h1 (y.1 0), h0 (y.2 0), h1 (y.2 0)]
      _ = ∑ r ∈ Finset.range N, M (r : ℤ) y := by
            apply Finset.sum_congr rfl
            intro r hr
            dsimp [g]
            rw [if_pos (Finset.mem_range.mp hr)]
  have hsum' :
      (∑ j : Fin N,
        eLpNorm (twistedAverage (psi j) (fun i x ↦ f.1 i x)) 2 volume ^ 2) =
      ENNReal.ofReal
        (prismForm n 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range N, M (j : ℤ) y)
          (fun i x ↦ F i x)) := by
    rw [hsum, hkernel]
  calc
    ∑ j : Fin N,
        eLpNorm
          (fun x ↦ twistedAverageAtScale (a (2 * (j : ℤ))) (fun u ↦ phi0 u)
                (fun i y ↦ f.1 i y) x -
              twistedAverageAtScale (a (2 * (j : ℤ) + 1)) (fun u ↦ phi1 u)
                (fun i y ↦ f.1 i y) x)
          2 volume ^ 2 =
        ENNReal.ofReal
          (prismForm n 1 (by omega) (by omega)
            (fun y => ∑ j ∈ Finset.range N, M (j : ℤ) y)
            (fun i x ↦ F i x)) := hleft.trans hsum'
    _ ≤ ENNReal.ofReal
        |prismForm n 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range N, M (j : ℤ) y)
          (fun i x ↦ F i x)| :=
      ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
        ENNReal.ofReal ((N : ℝ) ^ variationExponent n) := by
      simpa [Fnorm] using hprefix
end Auto
