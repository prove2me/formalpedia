-- Prove2me | solution 2 for GlobalTheory.UnitaryAvg.integrable_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:18:24.555488+00:00
-- url     : https://prove2.me/submissions/3fe56843-425c-43f4-94d8-bcbe67ecb809

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_67.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSFockColumnSubstitutionUnitaryStatement
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariants
import Theorems.hex_23.hex_69.Thm_GlobalTheory_UnitaryAvg_coeff_colSub_good
import Theorems.hex_95.hex_d4.Thm_GlobalTheory_UnitaryAvg_norm_cc
import Theorems.hex_06.hex_68.Thm_GlobalTheory_UnitaryAvg_measurable_cc
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnitaryAvg
open MvPolynomial GlobalTheory.MinorFrame
variable {ι : Type} [Fintype ι] {K : Type} [Group K] [MeasurableSpace K] {a d : ℕ}
namespace GlobalTheory.UnitaryAvg
theorem _root_.solution (ν : Measure K) [IsProbabilityMeasure ν] (n : ι → ℕ)
    (ρ : K →* (ι → Matrix.unitaryGroup (Fin a) ℂ))
    (hρ : ∀ τ i j, Measurable fun g => (ρ g τ : Matrix (Fin a) (Fin a) ℂ) i j) (P : Pol ι d a) (m : Var ι d a →₀ ℕ) :
    Integrable (fun g => cc n ρ g * coeff m (colSub (Mg ρ g) P)) ν := by
  obtain ⟨hm, C, hC⟩ := coeff_colSub_good ρ hρ P m
  refine Integrable.of_bound ((measurable_cc n ρ hρ).mul hm).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun g => ?_)
  rw [norm_mul, norm_cc, one_mul]
  exact hC g
end GlobalTheory.UnitaryAvg
