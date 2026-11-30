-- Prove2me | Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T07:41:48.54628+00:00
-- url     : https://prove2.me/theorems/312c657c-2b40-55cf-8a50-8ec97645fccd
-- title:
--   Block Index Of Weyl Shuffle
-- statement:
--   Definitions and structural lemmas for Block Index Of Weyl Shuffle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/BlockIndexOfWeylShuffle.lean

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier
namespace PositivityTheory.RgUd.CellA
variable {r m : ℕ}
variable (r m) in

def w2 : Equiv.Perm (Fin (r + m)) := (finCongr (add_comm r m)).trans finAddFlip
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.RgUd.CellA


