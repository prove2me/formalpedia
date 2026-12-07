-- Prove2me | Definitions.hex_c5.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LogarithmCompat
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LogarithmCompat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:53:47.103943+00:00
-- url     : https://prove2.me/theorems/c51a5d2c-92fe-549a-aae8-7bbd3618e168
-- title:
--   Logarithm Compat
-- statement:
--   Definitions and structural lemmas for Logarithm Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/LogarithmCompat.lean

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_43.hex_51.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_MemKerPowIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
end Formalism.BasicNotions.CmpTie


