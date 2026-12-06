-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.CoB.hq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:38:17.734429+00:00
-- url     : https://prove2.me/submissions/158822dc-1d9d-4e44-bca3-8f23fd692064

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_70.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_OneTmul
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_fe.hex_31.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DiffMem
import Theorems.hex_22.hex_ec.Thm_CrystallineSemistableComparison_HT_CoB_sub_H
import Theorems.hex_3b.hex_e5.Thm_GlobalTheory_CompanionTheory_FinOverO_sub_H
import Theorems.hex_dc.hex_c0.Thm_GlobalTheory_CompanionTheory_KFin_sq_surj
import Theorems.hex_b4.hex_83.Thm_GlobalTheory_CompanionTheory_NlZar_sq_surj
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
open CrystallineSemistableComparison.HT.CoB
namespace CrystallineSemistableComparison.HT.CoB
theorem _root_.solution {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L)) (ρ ρ' : ℤ) (h : ρ' ≤ 0) (j : ℕ) : Subsingleton (HQ Q ρ ρ' j) := by
  refine sub_H _ (fun T => ⟨fun x y => ?_⟩) j
  obtain ⟨x, hx, rfl⟩ := sq_surj _ _ x
  obtain ⟨y, hy, rfl⟩ := sq_surj _ _ y
  refine (sq_eq _ _ _ _).2 ?_
  change _ ∈ T.obj.pdPow ρ'.toNat
  rw [Int.toNat_eq_zero.2 h, T.obj.pdPow_zero]; trivial
end CrystallineSemistableComparison.HT.CoB
