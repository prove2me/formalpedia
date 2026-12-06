-- Prove2me | Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
-- name    : Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:11:16.778724+00:00
-- url     : https://prove2.me/theorems/ccfaa9db-d752-53ad-8ab4-303e31f937ca
-- title:
--   Fil Quot
-- statement:
--   Definitions and structural lemmas for Fil Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FilQuot.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.LocInh
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
section SlopeTestRemainingChoices
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
end SlopeTestRemainingChoices
end PositivityTheory.LocInh


