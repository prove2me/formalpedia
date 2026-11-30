-- Prove2me | solution 1 for Auto.aToLambda_fin_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:56.253108+00:00
-- url     : https://prove2.me/submissions/35850d38-fc1a-4fbe-a3b9-9796b5078e3a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_de.hex_72.Thm_Auto_aux_aToLambda_transformedFunctions_eLpNorm
public import Theorems.hex_f7.hex_a8.Thm_Auto_aux_aToLambda_explicit
public import Theorems.hex_1f.hex_d7.Thm_Auto_aux_aToLambda_explicit_prism_nonneg
public import Theorems.hex_ca.hex_56.Thm_Auto_aux_aToLambda_prismForm_fin_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open aux_aToLambda
namespace Auto
theorem _root_.solution {n J : ℕ} (hn : 1 ≤ n)
    (phi : Fin J → SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    ∃ F : Fin n → SchwartzMap (RealVector n) ℝ,
      (∀ i, ∀ p : ℝ≥0∞, eLpNorm (F i) p volume = eLpNorm (f i) p volume) ∧
      (∑ j, eLpNorm (twistedAverage (phi j) (fun i x ↦ f i x)) 2 volume ^ 2) =
        ENNReal.ofReal
          (prismForm n 1 (by omega) hn
            (fun y ↦ ∑ j, phi j (y.1 0) * phi j (y.2 0))
            (fun i x ↦ F i x)) := by
  cases n with
  | zero => omega
  | succ d =>
    refine ⟨transformedFunctions f, ?_, ?_⟩
    · intro i p
      exact transformedFunctions_eLpNorm f i p
    · calc
        (∑ j, eLpNorm (twistedAverage (phi j) (fun i x ↦ f i x)) 2 volume ^ 2) =
            ∑ j, ENNReal.ofReal
              (prismForm (d + 1) 1 (by omega) hn
                (fun y ↦ phi j (y.1 0) * phi j (y.2 0))
                (fun i x ↦ transformedFunctions f i x)) := by
              apply Finset.sum_congr rfl
              intro j _
              simpa using aux_aToLambda_explicit (phi j) f
        _ = ENNReal.ofReal
            (∑ j, prismForm (d + 1) 1 (by omega) hn
              (fun y ↦ phi j (y.1 0) * phi j (y.2 0))
              (fun i x ↦ transformedFunctions f i x)) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            simpa using aux_aToLambda_explicit_prism_nonneg (phi j) f
        _ = ENNReal.ofReal
            (prismForm (d + 1) 1 (by omega) hn
              (fun y ↦ ∑ j, phi j (y.1 0) * phi j (y.2 0))
              (fun i x ↦ transformedFunctions f i x)) := by
            rw [aux_aToLambda_prismForm_fin_sum phi f]
end Auto
