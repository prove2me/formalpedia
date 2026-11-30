-- Prove2me | Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T13:01:43.77507+00:00
-- url     : https://prove2.me/theorems/a831d285-09c1-5a01-875b-8ee182a0bc51
-- title:
--   Exists Emb Of Fixed
-- statement:
--   Definitions and structural lemmas for Exists Emb Of Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEmbOfFixed.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HWL.Letters
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.HWL.Letters
namespace GlobalTheory.HWL
end GlobalTheory.HWL


