-- Prove2me | Definitions.hex_53.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PLinearTermValue
-- name    : GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PLinearTermValue
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:16:46.251112+00:00
-- url     : https://prove2.me/theorems/53f5fa57-4d3e-40ba-80c4-8a09ced93b54
-- title:
--   PLinear Term Value
-- statement:
--   Definitions and structural lemmas for PLinear Term Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/PLinearTermValue.lean

import Mathlib
import Definitions.hex_47.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PSameFactorFormula
import Definitions.hex_a6.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PowerSums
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
namespace RestTerms
namespace Top
open MvPolynomial Finset
noncomputable section
def rowOne (r : ℕ) : Fin r → ℕ := fun i => if (i : ℕ) = 0 then 1 else 0
end
end Top
open Top MvPolynomial Finset
noncomputable section
end
end RestTerms
end GroundTheory.Heights₂.Heights


