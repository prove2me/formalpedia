-- Prove2me | solution 1 for Formalism.MainNotions.N.CylinderCountFamily.countCylAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:55:51.213235+00:00
-- url     : https://prove2.me/submissions/a4fee7b9-a1a9-4e1c-a10c-22f6723990d1

import Definitions.hex_e3.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCount
import Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
import Definitions.hex_2e.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CylinderCountFamily
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.FamilyNumericLemmas
variable (D : D7) {Dall Dgood : ℕ}
namespace Formalism.MainNotions.N.CylinderCountFamily
theorem _root_.solution (A : AllRowsAt D Dall Dgood) {n₀ : ℕ} {Alev C₃ c₃ cb : ℝ}
    (h1 : Formalism.MainNotions.S.CountE.CountIdempotentsClass Formalism.MainNotions.S.CountE.PCount D n₀ Alev C₃ c₃ cb)
    (hT : TieCountAt A n₀ Alev C₃ cb) (hP : PCountTie D A) : CountCylAt D A c₃ := by
  intro k S
  obtain ⟨b, h, hST, hgap, hC, hlf, hlb, -⟩ := hT
  exact h1 A.B.I b A.B.lam A.B.g (D.host.g (1 - k)) (A.eT (cyl D k S)) _ A.B.σ A.B.w _ A.B.σs A.B.tens
    A.B.μf A.B.fund A.B.R (A.ReT (cyl D k S)) h (hST k S).1 (hP k S) (hST k S).2 hgap hC hlf hlb
end Formalism.MainNotions.N.CylinderCountFamily
