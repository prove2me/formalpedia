-- Prove2me | Definitions.hex_13.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_MainE
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_MainE
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:36:20.023975+00:00
-- url     : https://prove2.me/theorems/13d64902-2716-534b-807a-98a066fa049a
-- title:
--   Main E
-- statement:
--   Definitions and structural lemmas for Main E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/BaseOrbits/MainE.lean

import Definitions.hex_b1.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_IsOpenOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GroundTheory.Automorphic.Whittaker
namespace PositivityTheory.RgUd.T.Nil.BasePf
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
abbrev Wz (e : Matrix (Fin n) (Fin n) k) : Type := {w : Fin n → k // e *ᵥ w = 0}
end PositivityTheory.RgUd.T.Nil.BasePf


