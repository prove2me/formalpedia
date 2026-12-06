-- Prove2me | Definitions.hex_1f.hex_91.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_JOCZero
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_JOCZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:49:53.93097+00:00
-- url     : https://prove2.me/theorems/1f91cab2-c0ac-5d7a-adc6-d2d1f287e851
-- title:
--   JOCZero
-- statement:
--   Definitions and structural lemmas for JOCZero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/JOCZero.lean

import Definitions.hex_94.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZeroEquiv
import Definitions.hex_89.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Zt2
import Definitions.hex_12.hex_aa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Zt3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.CmpTie.Incl
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]
end Formalism.BasicNotions.CmpTie.Incl


