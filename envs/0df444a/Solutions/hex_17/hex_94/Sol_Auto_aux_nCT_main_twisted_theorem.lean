-- Prove2me | solution 1 for Auto.aux_nCT_main_twisted_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:21:19.253149+00:00
-- url     : https://prove2.me/submissions/093dd8ec-7ba8-418e-aca9-d6a383251959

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
public import Theorems.hex_d0.hex_ff.Thm_Auto_aux_main_twisted_theorem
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
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {J : ℕ}
    {t : Fin (J + 1) → ℝ} (ht : ∀ i, 0 < t i)
    (ht' : StrictMono t)
    {f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ}
    (hf : ∀ i, eLpNorm (f i) ((2 : ℝ≥0∞) ^ min n (i.val + 2)) volume = 1) :
    ∑ j : Fin J, eLpNorm
        (fun x ↦ nCT.rescaledTwistedAverage (t j.succ)
            ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
            (fun i x ↦ f i x) x -
          nCT.rescaledTwistedAverage (t j.castSucc)
            ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
            (fun i x ↦ f i x) x)
        2 volume ^ 2 ≤
      (2 : ℝ≥0∞) ^ 666 * (J : ℝ≥0∞) ^
        (1 - (2 : ℝ) ^ (-(n : ℝ) + 2)) := by
  have hf' : ∀ i, eLpNorm (f i) ((2 : ℝ≥0∞) ^
      (i.val + min (n - i.val) 2)) volume = 1 := by
    intro i
    rw [show i.val + min (n - i.val) 2 = min n (i.val + 2) by omega]
    exact hf i
  by_cases hJ : 0 < J
  · have hmain := aux_main_twisted_theorem hn J hJ t ht' ht f hf'
    have hJreal : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
    simpa [nCT.rescaledTwistedAverage, nCT.rescale, nCT.twistedAverage,
      nCT.unitVector, EuclideanSpace.single, aux_rte_twistedAverageAtScale,
      aux_rte_twistedAverage,
      ← ENNReal.ofReal_rpow_of_pos (x := (J : ℝ)) hJreal] using hmain
  · have hJ0 : J = 0 := Nat.eq_zero_of_not_pos hJ
    subst J
    simp
end Auto
