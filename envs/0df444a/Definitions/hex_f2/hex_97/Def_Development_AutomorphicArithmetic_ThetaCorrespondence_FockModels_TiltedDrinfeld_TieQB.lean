-- Prove2me | Definitions.hex_f2.hex_97.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_TieQB
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_TieQB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:12:53.370326+00:00
-- url     : https://prove2.me/theorems/f297ddad-8959-502f-90e9-6f12407cfb33
-- title:
--   Tie QB
-- statement:
--   Definitions and structural lemmas for Tie QB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/TieQB.lean

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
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
namespace period_ring_base.DualB
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P} (T : LocTied6 l P AI)
end period_ring_base.DualB


