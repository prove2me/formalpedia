-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.chiR_laws
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:34:08.52962+00:00
-- url     : https://prove2.me/submissions/c501d9f6-c4f7-43eb-b3a5-e83045d51489

import Mathlib
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierCoeffMulCharConvAndHasDerivAt
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanPeriodicIndepOfCovolumeOne
import Definitions.hex_86.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SetIntegralPosOfPeriodicNonneg
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Theorems.hex_12.hex_36.Thm_GlobalTheory_ThetaAllChar_chi_add
import Theorems.hex_6c.hex_32.Thm_GlobalTheory_ThetaAllChar_chi_add_left
import Theorems.hex_e5.hex_82.Thm_GlobalTheory_ThetaAllChar_chi_ker
import Theorems.hex_4b.hex_03.Thm_GlobalTheory_ThetaAllChar_chi_zero_left
import Theorems.hex_d6.hex_7f.Thm_GlobalTheory_ThetaAllChar_continuous_chi
import Theorems.hex_da.hex_59.Thm_GlobalTheory_ThetaAllChar_norm_chi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem solution (hψ : IsCharAF D.host.F ψ) : (∀ a, Continuous (chiR ψ S T a)) ∧
    (∀ a x y, chiR ψ S T a (x + y) = chiR ψ S T a x * chiR ψ S T a y) ∧
    (∀ a b x, chiR ψ S T (a + b) x = chiR ψ S T a x * chiR ψ S T b x) ∧ (∀ x, chiR ψ S T 0 x = 1) ∧
    (∀ a x, ‖chiR ψ S T a x‖ = 1) ∧ ∀ x, (∀ a, chiR ψ S T a x = 1) ↔ x ∈ ratL T S := by
  refine ⟨fun a => continuous_chi hψ.1 _, fun a x y => chi_add _ _ _, fun a b x => ?_, fun x => ?_,
    fun a x => norm_chi hψ.2.1 _ _, fun x => chi_ker hψ x⟩
  · show chi ψ S T ((a + b : ratL T S) : WO S T) x = chi ψ S T a x * chi ψ S T b x
    rw [AddSubgroup.coe_add]
    exact chi_add_left _ _ _
  · show chi ψ S T ((0 : ratL T S) : WO S T) x = 1
    rw [ZeroMemClass.coe_zero]
    exact chi_zero_left x
