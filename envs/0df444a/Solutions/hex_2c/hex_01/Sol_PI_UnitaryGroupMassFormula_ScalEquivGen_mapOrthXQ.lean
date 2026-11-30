-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.mapOrthXQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:09:27.46166+00:00
-- url     : https://prove2.me/submissions/563e507c-14cc-4931-baba-5a9f13d89096

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_47.hex_ed.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memOrthQ
import Theorems.hex_90.hex_4a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_mapXQ
import Theorems.hex_ad.hex_1f.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_XflagSymmQ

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
    (h : ∀ j, (Xflag F' j).map (β : S.V →ₗ[E] S.V) = Xflag F'' j)
    {x : S.V} (hx : x ∈ orth S (Xsp F')) : β x ∈ orth S (Xsp F'') := by
  rw [memOrthQ] at hx ⊢
  intro y hy
  have h0 := hx (β.symm y) (mapXQ (XflagSymmQ h) hy)
  have e : S.hT (β (β.symm y)) (β x) = S.hT (β.symm y) x := hi (β.symm y) x
  rw [LinearEquiv.apply_symm_apply] at e
  rw [e]
  exact h0
end PI.UnitaryGroupMassFormula.ScalEquivGen
