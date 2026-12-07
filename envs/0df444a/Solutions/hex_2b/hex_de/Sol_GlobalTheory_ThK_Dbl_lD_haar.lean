-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.lD_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:34:18.877263+00:00
-- url     : https://prove2.me/submissions/66d6666b-6e6b-455f-a630-4ad16ca4f293

import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_3e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsEqAdelicCharMul
import Definitions.hex_6b.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumStarAndSchAStar
import Definitions.hex_5c.hex_60.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThetaBox
import Theorems.hex_79.hex_95.Thm_GlobalTheory_ThK_Dbl_lD_int
import Theorems.hex_f5.hex_d6.Thm_GlobalTheory_ThK_Dbl_box_mem
import Theorems.hex_0a.hex_2b.Thm_GlobalTheory_ThK_Dbl_borel_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GroundTheory.Automorphic.GJMatrix GroundTheory.Global
attribute [local instance 100000] measurableSpace_adeleRing
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
  {Φ : (κ ⊕ κ → AF F) → ℂ}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (ν : @Measure (κ → AF F) (borel _)) (hν : @Measure.IsAddHaarMeasure _ _ _ (borel _) ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ φ ∈ schA F κ, ∀ φ' ∈ schA F κ, lD F κ (boxFun φ (star φ')) = c * ∫ u, φ u * star (φ' u) ∂ν := by
  revert ν
  rw [← borel_eq]
  intro ν hν
  refine ⟨Measure.addHaarScalarFactor (adeleMeasurePi F) ν, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    fun φ h φ' h' => ?_⟩
  rw [lD_int (box_mem h h')]
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul (adeleMeasurePi F) ν, integral_smul_nnreal_measure]
  rfl
end GlobalTheory.ThK.Dbl
