-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.mapOrthXplusQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:49:24.733525+00:00
-- url     : https://prove2.me/submissions/8ad88ee9-fb13-4b3a-be8e-34cdc04bd271

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_36.hex_77.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memOrthXplusQ
import Theorems.hex_2c.hex_01.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_mapOrthXQ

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
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (hi : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (h : ∀ j, (Xflag F' j).map (β : S.V →ₗ[E] S.V) = Xflag F'' j) (hz : β F'.fl.z = F''.fl.z)
    {x : S.V} (hx : x ∈ orth S (Xplus F')) : β x ∈ orth S (Xplus F'') := by
  rw [memOrthXplusQ] at hx ⊢
  refine ⟨mapOrthXQ hi h hx.1, ?_⟩
  have e : S.hT (β F'.fl.z) (β x) = S.hT F'.fl.z x := hi F'.fl.z x
  rw [← hz, e]
  exact hx.2
end PI.UnitaryGroupMassFormula.ScalEquivGen
