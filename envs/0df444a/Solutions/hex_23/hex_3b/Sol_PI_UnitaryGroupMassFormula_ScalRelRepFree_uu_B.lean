-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalRelRepFree.uu_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:40:37.249108+00:00
-- url     : https://prove2.me/submissions/6b08ad4a-83e3-4e63-bc55-cee33fcdec2b

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalRelRepFree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T₀ T₁ : E} {F : LFlag S r T₀} {F' : LFlag S r T₁}
namespace PI.UnitaryGroupMassFormula.ScalRelRepFree
theorem _root_.solution : F.zt ∈ UU Λ F F' := by
  unfold UU
  exact Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
end PI.UnitaryGroupMassFormula.ScalRelRepFree
