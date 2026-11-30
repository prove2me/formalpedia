-- Prove2me | Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:13:50.951436+00:00
-- url     : https://prove2.me/theorems/a6a3298b-6500-5c4e-b510-8c3a0e826b12
-- title:
--   Exists Clopen Sep
-- statement:
--   Definitions and structural lemmas for Exists Clopen Sep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/ExistsClopenSep.lean

import Definitions.hex_29.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_LocChi
import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
namespace PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
section Sep
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
variable [SigmaCompactSpace X]
end Sep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
end PositivityTheory.RgUd.TP.Loc.Psplit


