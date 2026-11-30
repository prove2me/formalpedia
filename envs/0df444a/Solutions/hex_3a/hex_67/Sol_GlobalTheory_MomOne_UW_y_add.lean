-- Prove2me | solution 1 for GlobalTheory.MomOne.UW.y_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:00:20.262203+00:00
-- url     : https://prove2.me/submissions/0fef6f59-6b91-46c7-aa04-8ad8a3522e65

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Theorems.hex_a8.hex_4b.Thm_GlobalTheory_MomOne_UW_x_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)
namespace GlobalTheory.MomOne.UW
theorem _root_.solution {l : ℂ} (hl : l ∈ M.L.lattice) (z : ℂ) : M.y (z + l) = M.y z := by
  have hp := M.L.derivWeierstrassP_add_coe z ⟨l, hl⟩
  simp only at hp
  simp only [Mdl.y, hp, x_add M hl]
end GlobalTheory.MomOne.UW
