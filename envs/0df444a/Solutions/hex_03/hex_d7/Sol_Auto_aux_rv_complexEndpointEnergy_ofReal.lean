-- Prove2me | solution 1 for Auto.aux_rv_complexEndpointEnergy_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:20:54.388139+00:00
-- url     : https://prove2.me/submissions/d8cc7349-1e23-4ad6-aed3-fcd928953476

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
public import Theorems.hex_e8.hex_15.Thm_Auto_aux_rv_complexTwistedAverageAtScale_ofReal

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n J : ℕ} (t : Fin (J + 1) → ℝ)
    (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℝ) :
    complexEndpointEnergy J t χ (fun i x ↦ (f i x : ℂ)) =
      endpointEnergy J t χ f := by
  unfold complexEndpointEnergy endpointEnergy
  apply Finset.sum_congr rfl
  intro j _
  have hsub :
      (fun x ↦ complexTwistedAverageAtScale (t j.succ) χ
          (fun i y ↦ (f i y : ℂ)) x -
        complexTwistedAverageAtScale (t j.castSucc) χ
          (fun i y ↦ (f i y : ℂ)) x) =
        fun x ↦ ((Auto.rteTwistedAverageAtScale (t j.succ) χ f x -
          Auto.rteTwistedAverageAtScale (t j.castSucc) χ f x : ℝ) : ℂ) := by
    funext x
    rw [aux_rv_complexTwistedAverageAtScale_ofReal,
      aux_rv_complexTwistedAverageAtScale_ofReal]
    push_cast
    rfl
  rw [hsub]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [] with x
  exact Complex.norm_real _
end Auto
