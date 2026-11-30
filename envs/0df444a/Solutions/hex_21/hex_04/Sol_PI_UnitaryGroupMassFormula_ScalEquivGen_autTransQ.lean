-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.autTransQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:45:21.290231+00:00
-- url     : https://prove2.me/submissions/c8253b2f-d09c-4baf-86d1-b636747b1bad

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_a5.hex_98.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_isomTransQ
import Theorems.hex_b0.hex_10.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_fwdMemQ
import Theorems.hex_e8.hex_d2.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_bwdMemQ
import Theorems.hex_19.hex_c3.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_gmapOfQ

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
variable {r : ℕ} {T' : E} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
variable {Λ : Submodule (𝓞 E) S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution {γ : S.V ≃ₗ[E] S.V} (h1 : IsAutLam S Λ β) (h2 : IsAutLam S Λ γ) :
    IsAutLam S Λ (β.trans γ) :=
  ⟨isomTransQ h1.1 h2.1, gmapOfQ (fun x hx => fwdMemQ h2 (fwdMemQ h1 hx))
    (fun x hx => by rw [LinearEquiv.symm_trans_apply]; exact bwdMemQ h1 (bwdMemQ h2 hx))⟩
end PI.UnitaryGroupMassFormula.ScalEquivGen
