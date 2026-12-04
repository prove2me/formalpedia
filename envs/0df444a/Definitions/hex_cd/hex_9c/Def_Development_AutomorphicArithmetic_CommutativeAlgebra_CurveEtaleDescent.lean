-- Prove2me | Definitions.hex_cd.hex_9c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CurveEtaleDescent
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_CurveEtaleDescent
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T14:48:01.368889+00:00
-- url     : https://prove2.me/theorems/cd9ce356-b218-53e7-b9b4-4cc8ae5004e7
-- title:
--   Curve Etale Descent
-- statement:
--   Definitions and structural lemmas for Curve Etale Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CurveEtaleDescent.lean

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_5a.hex_59.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CechDescentTwistOfProperSurjectiveStrictlyHensel
import Definitions.hex_dc.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EquivOfStalkwiseBaseChange
import Definitions.hex_8a.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_TateTwistFinitary
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechLevelRepresentableStatement
import Definitions.hex_cb.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechNerveBaseChangeIsPullbackStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4


