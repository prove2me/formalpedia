-- Prove2me | solution 1 for Auto.permutation_of_endpoint_estimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:22:18.123584+00:00
-- url     : https://prove2.me/submissions/014e5c24-bed7-4c28-b6a9-5712a0df3a75

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_c5.hex_e3.Thm_Auto_eLpNorm_permutedSchwartz
public import Theorems.hex_c4.hex_c8.Thm_Auto_endpointEnergy_permuted
public import Theorems.hex_63.hex_d7.Thm_Auto_endpointEstimate_homogeneous
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (J : ℕ) (hJ : 0 < J)
    (t : Fin (J + 1) → ℝ) (ht : StrictMono t) (htpos : ∀ j, 0 < t j)
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) :
    endpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 666) *
        ENNReal.ofReal ((J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))) *
          ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2 := by
  calc
    endpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) =
        endpointEnergy J t unitIntervalKernel (fun i x ↦ permutedSchwartz π f i x) :=
      (endpointEnergy_permuted hn π J t htpos f).symm
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 666) *
        ENNReal.ofReal ((J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))) *
          ∏ i, eLpNorm (permutedSchwartz π f i) (mainEndpointExponent n i) volume ^ 2 :=
      endpointEstimate_homogeneous hn J hJ t ht htpos (permutedSchwartz π f)
    _ = ENNReal.ofReal ((2 : ℝ) ^ 666) *
        ENNReal.ofReal ((J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))) *
          ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2 := by
      have hprod :
          (∏ i, eLpNorm (permutedSchwartz π f i) (mainEndpointExponent n i) volume ^ 2) =
            ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2 := by
        calc
          ∏ i, eLpNorm (permutedSchwartz π f i) (mainEndpointExponent n i) volume ^ 2 =
              ∏ i, eLpNorm (permutedSchwartz π f (π i))
                (mainEndpointExponent n (π i)) volume ^ 2 :=
            (Equiv.prod_comp π fun k ↦
              eLpNorm (permutedSchwartz π f k) (mainEndpointExponent n k) volume ^ 2).symm
          _ = ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2 := by
            apply Finset.prod_congr rfl
            intro i _
            rw [eLpNorm_permutedSchwartz]
            simp
      rw [hprod]
end Auto
