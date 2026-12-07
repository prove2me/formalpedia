-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.cmp_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:12:13.915603+00:00
-- url     : https://prove2.me/submissions/a20bb1b2-3a49-4db1-bc2e-4a490c683aef

import Definitions.hex_12.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFPlain
import Definitions.hex_c5.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LogarithmCompat
import Definitions.hex_da.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFIncl
import Definitions.hex_cb.hex_47.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocTied6OfCmp
import Definitions.hex_76.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonOfComparison
import Definitions.hex_ec.hex_44.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonFromAlternative
import Theorems.hex_db.hex_7f.Thm_Formalism_BasicNotions_CmpTie_compat_F

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
namespace Formalism.BasicNotions.CmpTie
theorem _root_.solution (l : ℕ) [Fact l.Prime] : Cmp l := ⟨_, _, _, compat_F l⟩
end Formalism.BasicNotions.CmpTie
