-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.scalarReflQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:38:56.971839+00:00
-- url     : https://prove2.me/submissions/8fc05660-c113-42b3-aa13-876467157afa

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_e3.hex_84.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_sgShiftQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution : IsScalar Λ F F' F' (LinearEquiv.refl E S.V) := by
  intro y1 _ y2 _ y1' _ y2'' _ h12 h21 al al'
  have h21' : y2'' - y1' ∈ Xsp F' := h21
  refine ⟨fun h => sgShiftQ h h12 h21', fun h => sgShiftQ h ?_ ?_⟩
  · rw [← neg_sub]
    exact neg_mem h12
  · rw [← neg_sub]
    exact neg_mem h21'
end PI.UnitaryGroupMassFormula.ScalEquivGen
