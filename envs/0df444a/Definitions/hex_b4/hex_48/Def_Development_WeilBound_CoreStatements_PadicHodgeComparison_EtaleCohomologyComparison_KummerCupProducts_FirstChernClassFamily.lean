-- Prove2me | Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T20:37:50.353285+00:00
-- url     : https://prove2.me/theorems/b448e5e3-3fd9-58e3-8257-7079fc07d28a
-- title:
--   First Chern Class Family
-- statement:
--   Definitions and structural lemmas for First Chern Class Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.E
open CH GlobalTheory.EtC
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {C : Type 1} [Category.{0} C]
end CrystallineSemistableComparison.E


