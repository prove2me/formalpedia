-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalRelRepFree.nl_symm_XLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:48:32.272133+00:00
-- url     : https://prove2.me/submissions/e79cc98c-d9bb-4c99-8d65-8c0574afb4d1

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
import Theorems.hex_87.hex_45.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_aut_symm_mem
import Theorems.hex_67.hex_83.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_XLam
import Theorems.hex_09.hex_f9.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_symm_X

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
theorem _root_.solution (hn : n ∈ NLam Λ G) {v : S.V} (hv : v ∈ XLam Λ G) : n.symm v ∈ XLam Λ G := by
  have hA : IsAutLam S Λ n := by
    unfold NLam at hn
    exact hn.1
  rw [mem_XLam] at hv ⊢
  exact ⟨aut_symm_mem hA hv.1, nl_symm_X hn hv.2⟩
end PI.UnitaryGroupMassFormula.ScalRelRepFree
