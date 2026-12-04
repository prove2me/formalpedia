-- Prove2me | Definitions.hex_54.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_ThetaAlgebraMap_ThAlgebraMap
-- name    : Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_ThetaAlgebraMap_ThAlgebraMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:49:04.650417+00:00
-- url     : https://prove2.me/theorems/5487f4d2-1de5-5dad-9c8b-12e4d67aeb9e
-- title:
--   Th Algebra Map
-- statement:
--   Definitions and structural lemmas for Th Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/ThetaAlgebraMap/ThAlgebraMap.lean

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
namespace EstT
variable {l : ℕ} [Fact l.Prime]
end EstT
end period_ring_base


