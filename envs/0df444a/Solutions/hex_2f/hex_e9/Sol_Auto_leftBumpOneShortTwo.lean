-- Prove2me | solution 1 for Auto.leftBumpOneShortTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:07:01.192344+00:00
-- url     : https://prove2.me/submissions/6faa5ef4-c56e-4b24-a235-871bf112ea51

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_5a.hex_23.Thm_Auto_aux_mainAuxOne_extend_dyadic_chain
public import Theorems.hex_c3.hex_75.Thm_Auto_aux_leftBumpOneShort_continuous_aToLambda_integralFct
public import Theorems.hex_2f.hex_bc.Thm_Auto_aux_leftBumpOneShort_zero_energy_sum
public import Theorems.hex_e5.hex_2b.Thm_Auto_aux_leftBumpOneShort_scaled_integralM_prefix
public import Theorems.hex_d1.hex_a9.Thm_Auto_aux_leftBumpOneShortTwo_normalized_diagonal_bound
public import Theorems.hex_88.hex_f1.Thm_Auto_phiFourSchwartz_apply
public import Theorems.hex_37.hex_c9.Thm_Auto_phiFour_T_eq


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n)
    (k : ℤ) (hk : k ≤ -1) (J : ℕ) (hJ : 0 < J)
    (ell : aux_dyadicChain J) :
    ∑ j : Fin J,
      ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)) *
        ∫⁻ t in Set.Icc (1 : ℝ) 2,
          ENNReal.ofReal t⁻¹ *
            eLpNorm
              (twistedAverageAtScale ((2 : ℝ) ^ (ell.1 j.castSucc) * t)
                (Auto.aux_T (windowBasedBumpFunctions.phiFour b k))
                (fun i x ↦ f.1 i x))
              2 volume ^ 2 ≤
      ENNReal.ofReal (C_leftBumpOneShortTwo n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  classical
  cases n with
  | zero => omega
  | succ d =>
    have hd : 1 ≤ d := by omega
    obtain ⟨a, ha, ha_restrict⟩ := aux_mainAuxOne_extend_dyadic_chain J hJ ell
    let D : ℝ := aux_leftBumpOneShortTwo_normalizer
    let P : ℝ := Real.rpow 2 ((k : ℝ) / 2)
    let c : ℝ := D⁻¹ * P
    let psi : SchwartzMap ℝ ℝ := tBumpSchwartz (phiFourSchwartz b k)
    let E : Fin J → ℝ≥0∞ := fun j =>
      ∫⁻ t in Set.Icc (1 : ℝ) 2,
        ENNReal.ofReal t⁻¹ *
          eLpNorm
            (twistedAverageAtScale ((2 : ℝ) ^ (ell.1 j.castSucc) * t)
              (Auto.aux_T
                (windowBasedBumpFunctions.phiFour b k))
              (fun i x => f.1 i x))
            2 volume ^ 2
    have hD : 0 < D := by
      simpa only [D] using aux_leftBumpOneShortTwo_normalizer_pos
    have hP : 0 < P := by
      dsimp [P]
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hc : 0 < c := mul_pos (inv_pos.mpr hD) hP
    have hPc : D * c = P := by
      dsimp [c]
      field_simp [hD.ne']
    have henergy : ∀ j : Fin J,
        E j = ENNReal.ofReal
          (prismForm (d + 1) 1 (by omega) (by omega)
            (aux_leftBumpOneShort_integralM (a (j : ℤ)) psi)
            (fun i x =>
              Auto.aux_aToLambda.transformedFunctions f.1 i x)) := by
      intro j
      dsimp [E]
      rw [← ha_restrict j]
      simpa only [psi, aux_leftBumpOneShortTwo_tBump_eq_aux_T,
        phiFourSchwartz_apply] using
        aux_leftBumpOneShort_continuous_aToLambda_integralFct d
          (a (j : ℤ)) (ha (j : ℤ)).1 psi f.1
    change ∑ j : Fin J, ENNReal.ofReal P * E j ≤
      ENNReal.ofReal (C_leftBumpOneShortTwo (d + 1)) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1))
    let K : RealPlane → ℝ := fun v => c *
      integralFctKernel (fun x => psi x) (WithLp.toLp 2 ![v.1, v.2])
    by_cases hzero : K = 0
    · have hsum := aux_leftBumpOneShort_zero_energy_sum c hc psi hzero a f P E henergy
      rw [hsum]
      exact bot_le
    · have hTformula : ∀ x : ℝ,
        Auto.aux_T
            (windowBasedBumpFunctions.phiFour b k) x =
          (2 : ℝ) ^ k *
            (Auto.aux_T
              (windowBasedBumpFunctions.thetaTilde b) (x - (2 : ℝ) ^ (-k)) +
              (2 : ℝ) ^ (-k) * windowBasedBumpFunctions.theta b
                (x - (2 : ℝ) ^ (-k))) := by
          intro x
          exact congrFun (phiFour_T_eq b k) x
      let Psi : WhitneyKernelData := aux_leftBumpOneShortTwo_whitneyData b k hk hTformula
        (by simpa only [K, c, D, P, psi, aux_leftBumpOneShortTwo_tBump_eq_aux_T,
          phiFourSchwartz_apply] using hzero)
        (fun m hm xi => by
          simpa only [D, P, aux_leftBumpOneShortTwo_normalizer] using
            aux_leftBumpOneShortTwo_normalized_diagonal_bound b k hk m hm xi)
      have hPsi : Psi.kernel = fun v : RealPlane => c *
          integralFctKernel (fun x => psi x) (WithLp.toLp 2 ![v.1, v.2]) := by
        dsimp [Psi]
        rfl
      have hmain := aux_leftBumpOneShort_scaled_integralM_prefix hd D P c hD hc hPc
        psi a ha f hJ b.phi0 b.phi1 b.universalPair Psi hPsi E henergy
      have hconst : D * C_inductPositiveTermsReductionWhitney (d + 1) =
          C_leftBumpOneShortTwo (d + 1) := by
        dsimp [D, aux_leftBumpOneShortTwo_normalizer]
        unfold C_leftBumpOneShortTwo
        ring
      calc
        ∑ j : Fin J, ENNReal.ofReal P * E j ≤
            ENNReal.ofReal (D * C_inductPositiveTermsReductionWhitney (d + 1)) *
              ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1)) := hmain
        _ = ENNReal.ofReal (C_leftBumpOneShortTwo (d + 1)) *
              ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1)) := by
              rw [hconst]
end Auto
