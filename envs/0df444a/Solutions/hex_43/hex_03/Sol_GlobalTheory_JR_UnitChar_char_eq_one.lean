-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.char_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:47:05.796384+00:00
-- url     : https://prove2.me/submissions/10caddee-bc27-46fe-ba0d-45e36f1397cf

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Theorems.hex_0c.hex_38.Thm_GlobalTheory_JR_UnitChar_hom_eq_one_of_bddPow
import Theorems.hex_16.hex_32.Thm_GlobalTheory_JR_UnitChar_real_eq_one
import Theorems.hex_f9.hex_a3.Thm_GlobalTheory_JR_UnitChar_two_ne_zero_of_unram
import Theorems.hex_f8.hex_7f.Thm_GlobalTheory_JR_UnitChar_isCompact_bdd
import Theorems.hex_3f.hex_72.Thm_GlobalTheory_JR_UnitChar_bddPow_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {E : Type} [NontriviallyNormedField E] [StarRing E]
variable {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution [hU : Unram F E] (r : ℕ) (ch : unitaryGroup (Fin r) E →* ℝ) (hc : Continuous ch)
    (hpos : ∀ g, 0 < ch g) (g : unitaryGroup (Fin r) E) : ch g = 1 := by
  haveI := hU.ultraE
  haveI := hU.lcE
  haveI : ProperSpace E := ProperSpace.of_locallyCompactSpace E
  haveI : NormedStarGroup E := ⟨fun y => (hU.norm_star y).le⟩
  refine hom_eq_one_of_bddPow hU.norm_star (two_ne_zero_of_unram (F := F)) ch (fun g hg => ?_) g
  obtain ⟨B, hB⟩ := hg
  obtain ⟨B', hB'⟩ := bddPow_inv hU.norm_star ⟨B, hB⟩
  obtain ⟨T, hT⟩ := (isCompact_bdd r (max B B')).exists_bound_of_continuousOn hc.continuousOn
  have hxy : ch g * ch g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  refine real_eq_one (hpos g) (hpos g⁻¹) hxy (C := T) (fun n => ?_) (fun n => ?_)
  · rw [← map_pow]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hT _ fun i j => (hB n i j).trans (le_max_left _ _))
  · rw [← map_pow]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hT _ fun i j => (hB' n i j).trans (le_max_right _ _))
end GlobalTheory.JR.UnitChar
