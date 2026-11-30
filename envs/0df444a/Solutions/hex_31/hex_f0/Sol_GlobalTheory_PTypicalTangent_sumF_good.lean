-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.sumF_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:11:16.361337+00:00
-- url     : https://prove2.me/submissions/287b91ca-6984-4365-812c-4d5d397b2e4d

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
import Theorems.hex_d0.hex_c6.Thm_GlobalTheory_PTypicalTangent_sumList_eq
import Theorems.hex_a3.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptSumL_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.PTypicalTangent
theorem _root_.solution (G : LogFGL v d) {m : ℕ} (g : Fin m → Fin d → PowerSeries C)
    (h : ∀ j, PTGood v (g j)) : PTGood v (G.sumF g) := by
  rw [LogFGL.sumF, sumList_eq]
  exact ptSumL_good G _ fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact h j
end GlobalTheory.PTypicalTangent
