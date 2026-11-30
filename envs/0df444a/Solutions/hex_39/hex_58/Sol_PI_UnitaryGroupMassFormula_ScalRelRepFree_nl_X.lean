-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalRelRepFree.nl_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:36:56.23361+00:00
-- url     : https://prove2.me/submissions/0e140a85-f266-492c-91cc-544eaaa96498

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
import Theorems.hex_7c.hex_45.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_Xa_ge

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
theorem _root_.solution (hn : n ∈ NLam Λ G) {v : S.V} (hv : v ∈ Xsp G) : n v - v ∈ Xsp G := by
  unfold NLam at hn
  obtain ⟨-, h1, -⟩ := hn
  have h2 := h1 r v (by rw [Xa_ge G (by omega : r ≤ r + 1)]; exact hv)
  rwa [Xa_ge G le_rfl] at h2
end PI.UnitaryGroupMassFormula.ScalRelRepFree
