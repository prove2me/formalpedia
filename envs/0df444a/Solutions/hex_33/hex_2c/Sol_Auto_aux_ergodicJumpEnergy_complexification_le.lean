-- Prove2me | solution 1 for Auto.aux_ergodicJumpEnergy_complexification_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:18:30.465719+00:00
-- url     : https://prove2.me/submissions/35f33780-fbcc-4504-8b27-d161b67177f9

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
public import Theorems.hex_9e.hex_bc.Thm_Auto_eLpNorm_ergodicAverage_sub_complex_le_sum
public import Theorems.hex_65.hex_60.Thm_Auto_aux_ennreal_sq_sum_le_card_mul_sum_sq

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n J : ℕ} (S : aux_ErgodicSystem X μ n)
    (N : Fin (J + 1) → ℕ) (f : Fin n → X → ℂ)
    (hmem : ∀ ε : Fin n → Fin 2, ∀ j : Fin J,
      MemLp (fun x ↦ aux_realErgodicAverage S (N j.succ) (complexComponent ε f) x -
        aux_realErgodicAverage S (N j.castSucc) (complexComponent ε f) x) 2 μ) :
    aux_ergodicJumpEnergy S N f ≤
      (Fintype.card (Fin n → Fin 2) : ℝ≥0∞) *
        ∑ ε : Fin n → Fin 2, aux_realErgodicJumpEnergy S N (complexComponent ε f) := by
  unfold aux_ergodicJumpEnergy aux_realErgodicJumpEnergy
  calc
    ∑ j : Fin J, eLpNorm
        (fun x ↦ ergodicAverage S (N j.succ) f x -
          ergodicAverage S (N j.castSucc) f x) 2 μ ^ 2 ≤
        ∑ j : Fin J, (∑ ε : Fin n → Fin 2, eLpNorm
          (fun x ↦ aux_realErgodicAverage S (N j.succ) (complexComponent ε f) x -
            aux_realErgodicAverage S (N j.castSucc) (complexComponent ε f) x) 2 μ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left'
        (eLpNorm_ergodicAverage_sub_complex_le_sum S (N j.succ) (N j.castSucc) f
          (fun ε ↦ hmem ε j)) _
    _ ≤ ∑ j : Fin J, (Fintype.card (Fin n → Fin 2) : ℝ≥0∞) *
        ∑ ε : Fin n → Fin 2, eLpNorm
          (fun x ↦ aux_realErgodicAverage S (N j.succ) (complexComponent ε f) x -
            aux_realErgodicAverage S (N j.castSucc) (complexComponent ε f) x) 2 μ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact aux_ennreal_sq_sum_le_card_mul_sum_sq _ (fun ε ↦ (hmem ε j).eLpNorm_ne_top)
    _ = (Fintype.card (Fin n → Fin 2) : ℝ≥0∞) *
        ∑ ε : Fin n → Fin 2, ∑ j : Fin J, eLpNorm
          (fun x ↦ aux_realErgodicAverage S (N j.succ) (complexComponent ε f) x -
            aux_realErgodicAverage S (N j.castSucc) (complexComponent ε f) x) 2 μ ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
end Auto
