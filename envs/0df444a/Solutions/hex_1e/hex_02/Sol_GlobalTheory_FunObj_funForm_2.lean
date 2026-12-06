-- Prove2me | solution 2 for GlobalTheory.FunObj.funForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:08.832688+00:00
-- url     : https://prove2.me/submissions/01c8af52-06c4-4119-8d3a-50afb3de1be0

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Theorems.hex_53.hex_0b.Thm_GlobalTheory_FunObj_isFunForm_iff_eq
import Theorems.hex_d2.hex_fa.Thm_GlobalTheory_FunObj_funEquiv_rhoK
import Theorems.hex_61.hex_fc.Thm_GlobalTheory_FunObj_funEquiv_mem_nabStd
import Theorems.hex_d4.hex_24.Thm_GlobalTheory_FunObj_funEquiv_mem_delStd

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
omit [NumberField K]
namespace GlobalTheory.FunObj
theorem _root_.solution : ∃ Φ : VV K σ ≃ₗ[K] VV K (fun τ => (σ τ).dual),
    (∀ F f, IsFunForm σ F f ↔ f = Φ F) ∧
    (∀ g F, Φ (rhoK σ g F) = rhoK (fun τ => (σ τ).dual) (invTrK g) (Φ F)) ∧
    ∀ [NumberField K] (F : VV K σ),
      (F.1 ∈ nabStd K σ ↔ (Φ F).1 ∈ nabStd K fun τ => (σ τ).dual) ∧
      (F.1 ∈ delStd K σ ↔ (Φ F).1 ∈ delStd K fun τ => (σ τ).dual) :=
  ⟨funEquiv σ, isFunForm_iff_eq σ, funEquiv_rhoK σ, fun F => ⟨funEquiv_mem_nabStd σ F, funEquiv_mem_delStd σ F⟩⟩
end GlobalTheory.FunObj
