-- Prove2me | Definitions.hex_17.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_UnifLC
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_UnifLC
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T18:49:28.265484+00:00
-- url     : https://prove2.me/theorems/172c2b7c-136b-5e67-bd01-1f126ff0525c
-- title:
--   Unif LC
-- statement:
--   Definitions and structural lemmas for Unif LC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/LocallyConstantCosets/UnifLC.lean

import Definitions.hex_2d.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_PsiBiUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker Set
namespace PositivityTheory.RgUd.TP.Nil.Fib2
open PositivityTheory.RgUd.T
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
end PositivityTheory.RgUd.TP.Nil.Fib2
end


