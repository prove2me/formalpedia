-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalRelRepFree.nl_sub_XLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:52.456805+00:00
-- url     : https://prove2.me/submissions/be8b18f2-8a94-4225-a7f0-28de35ea8ff2

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
import Theorems.hex_07.hex_06.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_aut_mem
import Theorems.hex_67.hex_83.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_XLam
import Theorems.hex_71.hex_89.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_orth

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
variable {Λ : Submodule (𝓞 E) S.V} {T₀ : E} {G : LFlag S r T₀} {n : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalRelRepFree
theorem _root_.solution (hn : n ∈ NLam Λ G) {v : S.V} (hl : v ∈ Λ) (ho : v ∈ orth S (Xsp G)) :
    n v - v ∈ XLam Λ G := by
  have hA : IsAutLam S Λ n := by
    unfold NLam at hn
    exact hn.1
  rw [mem_XLam]
  exact ⟨sub_mem (aut_mem hA hl) hl, nl_orth hn ho⟩
end PI.UnitaryGroupMassFormula.ScalRelRepFree
