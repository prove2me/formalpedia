-- Prove2me | Definitions.hex_6d.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_RelIndexLatConj
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_RelIndexLatConj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T02:33:51.999193+00:00
-- url     : https://prove2.me/theorems/6dca9b1c-e078-52d8-803c-2e85c9340218
-- title:
--   Rel Index Lat Conj
-- statement:
--   Definitions and structural lemmas for Rel Index Lat Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/RelIndexLatConj.lean

import Definitions.hex_66.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_OneAddMemZeroLattice
import Definitions.hex_80.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_DtExistsScaleFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic
namespace PositivityTheory.RgUd.T.Desc.SLT
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT.Bi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
end PositivityTheory.RgUd.T.Desc.SLT


