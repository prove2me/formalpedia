-- Prove2me | Definitions.hex_37.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_MemBzOfAdjoin
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_MemBzOfAdjoin
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T07:56:05.541328+00:00
-- url     : https://prove2.me/theorems/370e3644-6934-58a9-8744-7a1fac7a0ea6
-- title:
--   Mem Bz Of Adjoin
-- statement:
--   Definitions and structural lemmas for Mem Bz Of Adjoin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/MemBzOfAdjoin.lean

import Definitions.hex_75.hex_77.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_NilpotentTraces_TrNil
import Definitions.hex_17.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_CoefficientTraces_TraceAllHolds
import Definitions.hex_53.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_LinearConjugation_ToLinAlgEquivEq
import Definitions.hex_ac.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_RestrictionHomomorphisms_ResHomApply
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
namespace PositivityTheory.RgUd.T.Alg
open PositivityTheory.RgUd.T
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
end PositivityTheory.RgUd.T.Alg


