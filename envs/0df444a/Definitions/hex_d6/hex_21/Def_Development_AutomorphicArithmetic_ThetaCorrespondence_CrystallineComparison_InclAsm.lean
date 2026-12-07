-- Prove2me | Definitions.hex_d6.hex_21.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_InclAsm
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_InclAsm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:47:44.45649+00:00
-- url     : https://prove2.me/theorems/d621acfb-00e2-5a05-94f4-a2fa99126b85
-- title:
--   Incl Asm
-- statement:
--   Definitions and structural lemmas for Incl Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/InclAsm.lean

import Definitions.hex_a7.hex_eb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Bridge
import Definitions.hex_99.hex_6a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IsCrisDRAToBdRPlusIff
import Definitions.hex_1d.hex_c6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IsCrisDRAIff
import Definitions.hex_e6.hex_f4.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_Assembly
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


