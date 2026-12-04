-- Prove2me | Definitions.hex_ff.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColStableDisjoint
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColStableDisjoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:49.356287+00:00
-- url     : https://prove2.me/theorems/ff929a98-b3ee-5b62-ba5a-0050f1d3b5d6
-- title:
--   Exists Col Stable Disjoint
-- statement:
--   Definitions and structural lemmas for Exists Col Stable Disjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColStableDisjoint.lean

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_74.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AevalTotalDegreeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.MvPoly GlobalTheory.Harm Matrix
namespace GlobalTheory.DefLift
namespace Compl
variable {ι : Type} {m n : ℕ}
end Compl
end GlobalTheory.DefLift
end


