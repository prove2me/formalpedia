-- Prove2me | Definitions.hex_96.hex_4b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicCyclicCup_LAdicPassageNarrowDuality
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicCyclicCup_LAdicPassageNarrowDuality
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:22:31.203497+00:00
-- url     : https://prove2.me/theorems/964bdb9a-8ad3-5169-b21b-981663579bef
-- title:
--   LAdic Passage Narrow Duality
-- statement:
--   Definitions and structural lemmas for LAdic Passage Narrow Duality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicCyclicCup/LAdicPassageNarrowDuality.lean

import Mathlib
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PoincareDualityProjectivePoint
import Definitions.hex_40.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmoothOfEtSide
import Theorems.hex_37.hex_73.Thm_CrystallineSemistableComparison_Auxfc_E4
import Theorems.hex_50.hex_8d.Thm_CrystallineSemistableComparison_bock
import Theorems.hex_c3.hex_7c.Thm_CrystallineSemistableComparison_root
import Theorems.hex_ce.hex_f3.Thm_CrystallineSemistableComparison_sum
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_80.hex_73.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
namespace CrystallineSemistableComparison
structure ZIn2 : Prop where
  nat : GlobalTheory.EtC.DivisorNaturality
  ring : GlobalTheory.EtC.DivisorRingCompatibility
  a9 : GlobalTheory.EtC.A9
  a11 : GlobalTheory.EtC.A11
  e4 : GlobalTheory.EtC.E4
  core : GlobalTheory.EtC.PoincareDualityProjectivePoint
  top : GlobalTheory.EtC.PointClassOrder
  bock : InBock
  root : InRoot
  sum : InSum
def LAdicPassageNarrowDuality : Prop := ZIn2 → ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (G : Model l K → Prop),
  (∀ M, G M → M.Good) → CompM G → (∀ M, G M → ∀ d, M.Conn d → M.Geo) → EtSide G
end CrystallineSemistableComparison


