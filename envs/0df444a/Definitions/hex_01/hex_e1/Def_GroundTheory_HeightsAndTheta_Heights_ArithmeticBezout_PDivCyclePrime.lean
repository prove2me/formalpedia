-- Prove2me | Definitions.hex_01.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PDivCyclePrime
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PDivCyclePrime
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:46:18.937939+00:00
-- url     : https://prove2.me/theorems/01e140fb-4438-4795-b569-fb5d66fcb090
-- title:
--   PDiv Cycle Prime
-- statement:
--   Definitions and structural lemmas for PDiv Cycle Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PDivCyclePrime.lean

import Mathlib
import Definitions.hex_0a.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsMahler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {n : ℕ}
end GroundTheory.Heights₂.Heights


