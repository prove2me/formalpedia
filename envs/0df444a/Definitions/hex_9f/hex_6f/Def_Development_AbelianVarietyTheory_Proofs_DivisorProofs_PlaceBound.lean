-- Prove2me | Definitions.hex_9f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:36:00.419783+00:00
-- url     : https://prove2.me/theorems/9f6fba49-867f-55a8-aead-987f9890bb36
-- title:
--   Place Bound
-- statement:
--   Definitions and structural lemmas for Place Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaceBound.lean

import Mathlib
import Definitions.hex_83.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultSharpOfPlaceBound
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueLevelMultiplicity
import Definitions.hex_19.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNumBlockSetsMulGammaTwoSidedBounds
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityParabolicInductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.FinGL.MultSharpObj
open GlobalTheory.FinGL Formalism.L2.DIV
end GlobalTheory.FinGL.MultSharpObj


