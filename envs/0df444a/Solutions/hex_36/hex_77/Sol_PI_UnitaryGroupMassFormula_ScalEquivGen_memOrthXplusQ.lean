-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.memOrthXplusQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:41:30.641796+00:00
-- url     : https://prove2.me/submissions/45ed3896-24f5-4d90-a9b0-802b983fff98

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_47.hex_ed.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memOrthQ
import Theorems.hex_2b.hex_6a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_orthAntiQ
import Theorems.hex_cc.hex_bb.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_XspLeXplusQ
import Theorems.hex_5c.hex_ec.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_zMemXplusQ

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
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution {r : ℕ} {T : E} (F : LFlag S r T) {v : S.V} :
    v ∈ orth S (Xplus F) ↔ v ∈ orth S (Xsp F) ∧ S.hT F.fl.z v = 0 := by
  constructor
  · intro h
    exact ⟨orthAntiQ (XspLeXplusQ F) h, memOrthQ.mp h _ (zMemXplusQ F)⟩
  · rintro ⟨h1, h2⟩
    rw [memOrthQ]
    intro x hx
    change x ∈ F.fl.X ⊔ Submodule.span E {F.fl.z} at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
    have ha' : a ∈ Xsp F := ha
    rw [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, h2, smul_zero,
      memOrthQ.mp h1 a ha', add_zero]
end PI.UnitaryGroupMassFormula.ScalEquivGen
