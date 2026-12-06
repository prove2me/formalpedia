-- Prove2me | Definitions.hex_f5.hex_b1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafMain
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafMain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:52:53.142939+00:00
-- url     : https://prove2.me/theorems/f5b1a2b6-786e-5296-b910-f9baad20d707
-- title:
--   Leaf Main
-- statement:
--   Definitions and structural lemmas for Leaf Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/LeafMain.lean

import Definitions.hex_1f.hex_91.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_JOCZero
import Definitions.hex_d0.hex_10.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_JOCBounded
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


