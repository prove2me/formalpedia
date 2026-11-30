-- Prove2me | solution 1 for Auto.aux_nCT_main_ergodic_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:29:02.060279+00:00
-- url     : https://prove2.me/submissions/4bc4296e-a2fd-4b42-9af5-cc9444100877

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
public import Theorems.hex_37.hex_12.Thm_Auto_aux_ergodicAverageLp_enorm_sub
public import Theorems.hex_a7.hex_30.Thm_Auto_aux_main_ergodic_theorem
public import Theorems.hex_b0.hex_9a.Thm_Auto_aux_nCT_multipleErgodicAverage_eq_aux_ergodicAverage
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
theorem _root_.solution {X : Type u} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 2 ^ (n - 1) < r ∨ (n = 2 ∧ 2 ≤ r)) [SigmaFinite μ]
    {T : Fin n → X → X} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (hT' : ∀ i j x, (T i) (T j x) = (T j) (T i x)) {f : Fin n → X → ℂ}
    (hf : ∀ i, MemLp (f i) (2 * n) μ) :
    ∀ N, MemLp (nCT.multipleErgodicAverage f T N) 2 μ ∧
    nCT.variationSeminorm (eLpNorm · 2 μ) r (nCT.multipleErgodicAverage f T)
      ≤ ENNReal.ofReal (C_main_ergodic_theorem n r) * ∏ i, eLpNorm (f i) (2 * n) μ := by
  let S : aux_ErgodicSystem X μ n := {
    transformation := T
    measurePreserving := hT
    commutes := by
      intro i j x
      exact hT' i j x }
  have haverage (N : ℕ) :
      nCT.multipleErgodicAverage f T N = aux_ergodicAverage S N f := by
    simpa [S] using aux_nCT_multipleErgodicAverage_eq_aux_ergodicAverage S f (N := N)
  have hsource : (n = 2 ∧ 2 ≤ r) ∨
      (3 ≤ n ∧ (2 : ℝ) ^ ((n : ℝ) - 1) < r) := by
    by_cases hn2 : n = 2
    · left
      refine ⟨hn2, ?_⟩
      rcases hr with h | h
      · subst n
        norm_num at h ⊢
        exact h.le
      · exact h.2
    · right
      refine ⟨by omega, ?_⟩
      rcases hr with h | h
      · convert h using 1
        rw [← Real.rpow_natCast]
        congr
        simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)).symm
      · exact False.elim (hn2 h.1)
  have hvariation :
      nCT.variationSeminorm (eLpNorm · 2 μ) r (nCT.multipleErgodicAverage f T) =
        aux_naturalVariationSeminorm (aux_ergodicAverageLp (by omega) S f hf) r := by
    unfold nCT.variationSeminorm aux_naturalVariationSeminorm
    apply iSup_congr
    intro J
    apply iSup_congr
    intro N
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change eLpNorm (nCT.multipleErgodicAverage f T (N.1 j.succ) -
      nCT.multipleErgodicAverage f T (N.1 j.castSucc)) 2 μ ^ r =
      ‖aux_ergodicAverageLp (by omega) S f hf (N.1 j.succ) -
        aux_ergodicAverageLp (by omega) S f hf (N.1 j.castSucc)‖ₑ ^ r
    rw [haverage, haverage]
    change eLpNorm (fun x ↦ aux_ergodicAverage S (N.1 j.succ) f x -
      aux_ergodicAverage S (N.1 j.castSucc) f x) 2 μ ^ r =
      ‖aux_ergodicAverageLp (by omega) S f hf (N.1 j.succ) -
        aux_ergodicAverageLp (by omega) S f hf (N.1 j.castSucc)‖ₑ ^ r
    rw [aux_ergodicAverageLp_enorm_sub]
  have hmain := aux_main_ergodic_theorem hn S f hf hsource
  have hproduct :
      ENNReal.ofReal
          (C_main_ergodic_theorem n r *
            ∏ i, (eLpNorm (f i) (2 * n) μ).toReal) =
        ENNReal.ofReal (C_main_ergodic_theorem n r) *
          ∏ i, eLpNorm (f i) (2 * n) μ := by
    rw [ENNReal.ofReal_mul' (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact ENNReal.ofReal_toReal (hf i).eLpNorm_ne_top
  have hbound :
      nCT.variationSeminorm (eLpNorm · 2 μ) r (nCT.multipleErgodicAverage f T)
        ≤ ENNReal.ofReal (C_main_ergodic_theorem n r) *
          ∏ i, eLpNorm (f i) (2 * n) μ := by
    calc
      nCT.variationSeminorm (eLpNorm · 2 μ) r (nCT.multipleErgodicAverage f T) =
          aux_naturalVariationSeminorm (aux_ergodicAverageLp (by omega) S f hf) r := hvariation
      _ ≤ ENNReal.ofReal
          (C_main_ergodic_theorem n r *
            ∏ i, (eLpNorm (f i) (2 * n) μ).toReal) := hmain
      _ = ENNReal.ofReal (C_main_ergodic_theorem n r) *
          ∏ i, eLpNorm (f i) (2 * n) μ := hproduct
  intro N
  refine ⟨?_, hbound⟩
  rw [haverage]
  exact aux_ergodicAverage_memLp_two (by omega) S f hf
end Auto
