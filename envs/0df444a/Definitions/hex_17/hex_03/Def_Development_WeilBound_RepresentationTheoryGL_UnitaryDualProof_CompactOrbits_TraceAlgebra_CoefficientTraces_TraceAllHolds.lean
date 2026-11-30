-- Prove2me | Definitions.hex_17.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_CoefficientTraces_TraceAllHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_CoefficientTraces_TraceAllHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:40:21.795883+00:00
-- url     : https://prove2.me/theorems/17031a61-6158-5834-8faa-1a4119b99388
-- title:
--   Trace All Holds
-- statement:
--   Definitions and structural lemmas for Trace All Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/CoefficientTraces/TraceAllHolds.lean

import Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
namespace PositivityTheory.RgUd.T.Alg.Trall
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg
variable (k : Type) [Field k] [CharZero k]
end PositivityTheory.RgUd.T.Alg.Trall


