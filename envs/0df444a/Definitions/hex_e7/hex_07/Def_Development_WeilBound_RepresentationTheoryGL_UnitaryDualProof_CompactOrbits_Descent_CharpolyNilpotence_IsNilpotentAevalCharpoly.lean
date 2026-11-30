-- Prove2me | Definitions.hex_e7.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_CharpolyNilpotence_IsNilpotentAevalCharpoly
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_CharpolyNilpotence_IsNilpotentAevalCharpoly
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:40:39.962784+00:00
-- url     : https://prove2.me/theorems/e707e447-2ea3-534a-bb68-185e9d368a06
-- title:
--   Is Nilpotent Aeval Charpoly
-- statement:
--   Definitions and structural lemmas for Is Nilpotent Aeval Charpoly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/CharpolyNilpotence/IsNilpotentAevalCharpoly.lean

import Definitions.hex_05.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVan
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
namespace PositivityTheory.RgUd.T.Desc.JC
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] {n : ℕ}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.RgUd.T.Desc.JC


