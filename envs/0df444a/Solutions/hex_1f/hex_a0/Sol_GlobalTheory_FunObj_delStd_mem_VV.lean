-- Prove2me | solution 1 for GlobalTheory.FunObj.delStd_mem_VV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:54:48.864883+00:00
-- url     : https://prove2.me/submissions/e9474303-e05b-428c-adcb-c63f93be3a9b

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
open GlobalTheory GlobalTheory.FunObj
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ} (σ : ι → DomWeight n)
variable [NumberField K]
namespace GlobalTheory.FunObj
theorem _root_.solution (lam : ι → DomWeight n) : ∀ x ∈ delStd K lam, x ∈ VV K lam := by
  intro x hx
  have hle : delStd K lam ≤ (VV K lam).restrictScalars (NumberField.RingOfIntegers K) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, hF, rfl⟩
    refine Submodule.subset_span ⟨F, fun τ => ?_, rfl⟩
    obtain ⟨f, hf, e⟩ := hF τ
    rw [← e]
    exact dualWeylMap _ K _ _ _ _ _ (weylLeDual _ _ _ _ _ (funNat_antitone _) hf)
  exact hle hx
end GlobalTheory.FunObj
