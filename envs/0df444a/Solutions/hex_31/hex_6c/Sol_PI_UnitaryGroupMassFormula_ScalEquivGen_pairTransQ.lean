-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.pairTransQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:55:41.587873+00:00
-- url     : https://prove2.me/submissions/a269a634-fe81-4394-a13a-1b1d44abf699

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_21.hex_04.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_autTransQ
import Theorems.hex_bb.hex_be.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_iotaTransQ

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
variable {Λ : Submodule (𝓞 E) S.V} {r g : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' F''' : LFlag S r T'} {β γ : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (hP1 : IsPair Λ F F' F'' β g) (hP2 : IsPair Λ F F'' F''' γ g) :
    IsPair Λ F F' F''' (β.trans γ) g :=
  ⟨autTransQ hP1.1 hP2.1,
    fun j => by rw [LinearEquiv.coe_trans, Submodule.map_comp, hP1.2.1 j, hP2.2.1 j],
    by rw [LinearEquiv.trans_apply, hP1.2.2.1, hP2.2.2.1],
    iotaTransQ hP1.1 hP1.2.1 hP1.2.2.2 hP2.2.2.2⟩
end PI.UnitaryGroupMassFormula.ScalEquivGen
