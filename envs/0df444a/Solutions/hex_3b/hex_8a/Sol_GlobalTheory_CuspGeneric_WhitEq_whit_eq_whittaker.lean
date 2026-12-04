-- Prove2me | solution 1 for GlobalTheory.CuspGeneric.WhitEq.whit_eq_whittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:38:13.910858+00:00
-- url     : https://prove2.me/submissions/dfb9900e-b1f5-428f-aaa9-8e5bd12623f3

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IteratedColumnTransformEqGlobalWhittaker
import Theorems.hex_a2.hex_8f.Thm_GlobalTheory_CuspGeneric_WhitEq_whit_partialCoeff
import Theorems.hex_96.hex_89.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_self
import Theorems.hex_62.hex_be.Thm_GroundTheory_Automorphic_FourierWhittaker_whittaker_eq_partialCoeff
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep
noncomputable section
open MeasureTheory GroundTheory.Automorphic.FourierWhittaker
open GlobalTheory GlobalTheory.CuspGeneric GlobalTheory.CuspGeneric.WhitEq
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.CuspGeneric.WhitEq
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (F : GA E a → ℂ), 0 < a → Continuous F →
    (∀ (γ : GL (Fin a) E) (g : GA E a), F (ratGL E a γ * g) = F g) →
    GlobalTheory.CuspGeneric.whit (Circle.coeHom.compAddChar (GroundTheory.Global.adelicChar E)) (a - 1) F = GlobalTheory.JSW.whit F := by
  intro E _ _ a F ha hc hl
  have h := whit_partialCoeff F hl (a - 1) (by omega)
  rw [Nat.sub_add_cancel ha, partialCoeff_self] at h
  rw [h]
  funext g
  exact (whittaker_eq_partialCoeff hc ha g).symm
end GlobalTheory.CuspGeneric.WhitEq
