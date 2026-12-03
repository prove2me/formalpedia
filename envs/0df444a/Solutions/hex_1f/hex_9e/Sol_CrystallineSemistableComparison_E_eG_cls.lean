-- Prove2me | solution 1 for CrystallineSemistableComparison.E.eG_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T20:44:17.257475+00:00
-- url     : https://prove2.me/submissions/4624e81f-3381-4b18-b18e-588784d4561f

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
import Theorems.hex_7c.hex_4a.Thm_P2M_CrystallineSemistableComparison_E_pull_cls__0f9ac9765740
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
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH GlobalTheory.EtC
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {C : Type 1} [Category.{0} C]
namespace CrystallineSemistableComparison.E
theorem _root_.solution (hN : LcNat) (H : RIn l) (r : Roots l) (M : Model l K) (G : C ⥤ El M.P) (n : ℕ)
    (x : Ht (l ^ n) (sch.obj (gb M)) (2 : ℕ) 1) (z : Cn (probe H r (G ⋙ CategoryOfElements.π _) n).L 2)
    (hz : d (probe H r (G ⋙ CategoryOfElements.π _) n).L 2 z = 0)
    (he : (pts H r M G n).et 1 2 x = (cx (probe H r (G ⋙ CategoryOfElements.π _) n).L).cls z hz) :
    ∃ hz' : d (G ⋙ modF (AcrEl M.P n)) 2 (lcCo hN H r G n 2 z) = 0,
      eG hN H r M G n 1 2 x = (cx (G ⋙ modF (AcrEl M.P n))).cls (lcCo hN H r G n 2 z) hz' :=
  pull_cls' G (CategoryOfElements.π _) (testι l) (AcrA l n) (lcMor hN H r (G ⋙ CategoryOfElements.π _) n) z hz _ he
end CrystallineSemistableComparison.E
