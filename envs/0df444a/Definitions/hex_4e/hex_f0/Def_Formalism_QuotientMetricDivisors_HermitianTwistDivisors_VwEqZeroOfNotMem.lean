-- Prove2me | Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
-- name    : Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T18:39:36.092811+00:00
-- url     : https://prove2.me/theorems/4ef0914e-637f-41f5-b679-152de7dfa2cb
-- title:
--   Vw Eq Zero Of Not Mem
-- statement:
--   Definitions and structural lemmas for Vw Eq Zero Of Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/VwEqZeroOfNotMem.lean

import Mathlib
import Definitions.hex_08.hex_b1.Def_Formalism_QuotientMetricDivisors_StatementACE
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace Formalism.DivisionValues
namespace ValuationZeroReduction
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end ValuationZeroReduction
end Formalism.DivisionValues


