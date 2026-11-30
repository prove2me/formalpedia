-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalRelRepFree.aut_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:54:41.502257+00:00
-- url     : https://prove2.me/submissions/ce0a3def-66ed-42a9-95a7-a8615d54ceb5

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
variable {Λ : Submodule (𝓞 E) S.V}
namespace PI.UnitaryGroupMassFormula.ScalRelRepFree
theorem _root_.solution {φ : S.V ≃ₗ[E] S.V} (h : IsAutLam S Λ φ) {v : S.V} (hv : v ∈ Λ) : φ v ∈ Λ := by
  obtain ⟨-, h2⟩ := h
  rw [← h2]
  unfold Formalism.HermitianLatticesTheory.gmap
  exact Submodule.mem_map_of_mem hv
end PI.UnitaryGroupMassFormula.ScalRelRepFree
