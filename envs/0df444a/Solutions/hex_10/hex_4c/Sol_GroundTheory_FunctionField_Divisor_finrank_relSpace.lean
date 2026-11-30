-- Prove2me | solution 1 for GroundTheory.FunctionField.Divisor.finrank_relSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:12:10.028+00:00
-- url     : https://prove2.me/submissions/e6768699-abe0-4005-941c-fd4f1d9c1362

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor
open Repartition
namespace GroundTheory.FunctionField.Divisor
theorem _root_.solution {D E : Divisor k K} (h : D ≤ E) :
    (finrank k (relSpace D E) : ℤ) =
      (deg E - deg D) - ((finrank k (L E) : ℤ) - finrank k (L D)) := by
  have := (relSpace_finrank_of_le_of_deg_lt ((deg (E - D)).toNat + 1) h (by omega)).2
  omega
end GroundTheory.FunctionField.Divisor
