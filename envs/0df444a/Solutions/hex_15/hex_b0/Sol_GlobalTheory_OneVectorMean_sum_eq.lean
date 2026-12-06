-- Prove2me | solution 1 for GlobalTheory.OneVectorMean.sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:30.883225+00:00
-- url     : https://prove2.me/submissions/de6aa684-c00d-46bc-92c2-391ab6a5449e

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_dc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanOfWeilSiegel
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Definitions.hex_69.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramified
import Definitions.hex_d7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrthComplementOfUnitVectorAtRealPlace
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedAdditiveCharacterConductor
import Definitions.hex_43.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ArchimedeanDensityProductTestFunctionAtSignStatement
import Definitions.hex_8f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousDensitySelfDualLatticeIndicatorAtUnitStatement
import Definitions.hex_1a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanCcOfOneVectorCc
import Theorems.hex_36.hex_90.Thm_GlobalTheory_OneVectorMean_hE_eq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Count GlobalTheory.GaussMean
open Formalism.MainNotions.S (AutInst uMat)
open scoped TensorProduct Pointwise Topology
noncomputable section
open GlobalTheory GlobalTheory.OneVectorMean
variable (I : AutInst) (φ : InfinitePlace I.F → (Fin I.n → ℂ) → ℝ)
namespace GlobalTheory.OneVectorMean
theorem _root_.solution (β : I.E) (x : I.GA) :
    (∑' y : {y : Fin I.n → I.E // y ∈ lamX I x ∧ star y ⬝ᵥ (I.J *ᵥ y) = β},
      ENNReal.ofReal (∏ v, φ v (((uMat (x.1 v))⁻¹ * (I.P v)⁻¹) *ᵥ fun i => I.φ v (y.1 i)))) =
      ∑' X : {X : Fin 1 → Fin I.n → I.E | hE I.cm.sig I.J (X 0) (X 0) = β}, ENNReal.ofReal (term I φ x (X.1 0)) := by
  rw [tsum_subtype {X : Fin 1 → Fin I.n → I.E | hE I.cm.sig I.J (X 0) (X 0) = β}
    fun X => ENNReal.ofReal (term I φ x (X 0)), ← (Equiv.funUnique (Fin 1) (Fin I.n → I.E)).symm.tsum_eq]
  refine (tsum_subtype {y : Fin I.n → I.E | y ∈ lamX I x ∧ star y ⬝ᵥ (I.J *ᵥ y) = β} fun y =>
    ENNReal.ofReal (∏ v, φ v (((uMat (x.1 v))⁻¹ * (I.P v)⁻¹) *ᵥ fun i => I.φ v (y i)))).trans
    (tsum_congr fun y => ?_)
  by_cases h : star y ⬝ᵥ (I.J *ᵥ y) = β
  · rw [Set.indicator_of_mem (a := (Equiv.funUnique (Fin 1) (Fin I.n → I.E)).symm y)
      (by exact (hE_eq I y).trans h)]
    change _ = ENNReal.ofReal (term I φ x y)
    unfold term
    by_cases hy : y ∈ lamX I x
    · rw [Set.indicator_of_mem (by exact ⟨hy, h⟩), if_pos hy]
    · rw [Set.indicator_of_notMem (fun h' => hy h'.1), if_neg hy, ENNReal.ofReal_zero]
  · have h1 : (Equiv.funUnique (Fin 1) (Fin I.n → I.E)).symm y ∉
        {X : Fin 1 → Fin I.n → I.E | hE I.cm.sig I.J (X 0) (X 0) = β} := fun h' => by
      have h'' : hE I.cm.sig I.J y y = β := h'
      exact h ((hE_eq I y).symm.trans h'')
    rw [Set.indicator_of_notMem (fun h' => h h'.2), Set.indicator_of_notMem h1]
end GlobalTheory.OneVectorMean
