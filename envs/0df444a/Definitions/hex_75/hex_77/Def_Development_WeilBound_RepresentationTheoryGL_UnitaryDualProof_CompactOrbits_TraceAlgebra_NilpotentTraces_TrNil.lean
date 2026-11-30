-- Prove2me | Definitions.hex_75.hex_77.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_NilpotentTraces_TrNil
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_NilpotentTraces_TrNil
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:39:59.7004+00:00
-- url     : https://prove2.me/theorems/75772eaa-a20f-5de9-a9d1-4707a7199ebf
-- title:
--   Tr Nil
-- statement:
--   Definitions and structural lemmas for Tr Nil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/NilpotentTraces/TrNil.lean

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
open Matrix
namespace PositivityTheory.RgUd.T.Alg.Jcnil
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg
variable (k : Type) [Field k] [CharZero k]
end PositivityTheory.RgUd.T.Alg.Jcnil


