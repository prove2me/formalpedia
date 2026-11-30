-- Prove2me | Definitions.hex_6e.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_PsdLeftZero
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_PsdLeftZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:23:57.692136+00:00
-- url     : https://prove2.me/theorems/6e149141-95f6-5053-aab9-566b0c84b837
-- title:
--   Psd Left Zero
-- statement:
--   Definitions and structural lemmas for Psd Left Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/PsdLeftZero.lean

import Definitions.hex_d0.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ExistsMemBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
namespace PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.RgUd.Form.U.Shell


