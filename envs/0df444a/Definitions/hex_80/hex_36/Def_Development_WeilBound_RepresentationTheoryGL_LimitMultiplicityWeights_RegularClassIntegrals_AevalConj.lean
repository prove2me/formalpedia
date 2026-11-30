-- Prove2me | Definitions.hex_80.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_AevalConj
-- name    : Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_AevalConj
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:09:28.908769+00:00
-- url     : https://prove2.me/theorems/80361bbf-4b20-5285-894c-6491143db68c
-- title:
--   Aeval Conj
-- statement:
--   Definitions and structural lemmas for Aeval Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/AevalConj.lean

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_9b.hex_55.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix Polynomial
open scoped ContDiff ComplexConjugate
noncomputable section
namespace MainStatements.WeightKernel.PLagr
variable {n : ℕ}
end PLagr
end MainStatements.WeightKernel
end


