-- Prove2me | solution 1 for Auto.aux_leftBumpOneLong_tensor_whitney_dyadic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:07:53.832911+00:00
-- url     : https://prove2.me/submissions/7936d2bd-7679-4bea-b05d-e767ef0e448b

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
public import Theorems.hex_44.hex_ef.Thm_Auto_aux_mainAuxTwo_chain_to_dyadicChain
public import Theorems.hex_d3.hex_98.Thm_Auto_aux_leftBumpOneLong_tensor_whitney_prefix
public import Theorems.hex_b8.hex_fe.Thm_Auto_bootstrap


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (psi : SchwartzMap ℝ ℝ) (c : ℝ) (hc : 0 < c) (Psi : WhitneyKernelData)
    (hkernel : Psi.kernel = fun v => c * tensorSquare psi v)
    (f : ReductionNormalizedTuple n) :
    aux_dyadicVariationBound
      (4 * (c⁻¹ * C_inductPositiveTermsReductionWhitney n))
      (fun x => psi x) f.1 := by
  intro J hJ k
  have hsup :
      (⨆ ks : {u : Fin J → ℤ // StrictMono u},
        ∑ j, eLpNorm
          (twistedAverageAtScale ((2 : ℝ) ^ (ks.1 j)) (fun x => psi x)
            (fun i x => f.1 i x)) 2 volume ^ 2) ≤
        ENNReal.ofReal (c⁻¹ * C_inductPositiveTermsReductionWhitney n) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
    apply iSup_le
    intro ks
    obtain ⟨q, hq⟩ := aux_mainAuxTwo_chain_to_dyadicChain J hJ ks
    obtain ⟨a, ha, hrestrict⟩ := aux_mainAuxOne_extend_dyadic_chain J hJ q
    have hprefix := aux_leftBumpOneLong_tensor_whitney_prefix hn a ha psi c hc Psi hkernel f J hJ
    simpa only [hq, hrestrict] using hprefix
  calc
    aux_dyadicJumpEnergy (fun x => psi x) f.1 J k ≤
        twistedDyadicVariationEnergy (fun x => psi x) (fun i x => f.1 i x) J := by
      change twistedDyadicJumpEnergy (fun x => psi x) (fun i x => f.1 i x) J k ≤ _
      rw [twistedDyadicVariationEnergy]
      exact le_iSup (fun q : aux_dyadicChain J =>
        twistedDyadicJumpEnergy (fun x => psi x) (fun i x => f.1 i x) J q) k
    _ ≤ 4 * ⨆ ks : {u : Fin J → ℤ // StrictMono u},
        ∑ j, eLpNorm
          (twistedAverageAtScale ((2 : ℝ) ^ (ks.1 j)) (fun x => psi x)
            (fun i x => f.1 i x)) 2 volume ^ 2 :=
      bootstrap hn psi f.1 J
    _ ≤ 4 * (ENNReal.ofReal (c⁻¹ * C_inductPositiveTermsReductionWhitney n) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n)) := by
      simpa [mul_comm] using mul_le_mul_left hsup 4
    _ = ENNReal.ofReal (4 * (c⁻¹ * C_inductPositiveTermsReductionWhitney n)) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
      ring
end Auto
