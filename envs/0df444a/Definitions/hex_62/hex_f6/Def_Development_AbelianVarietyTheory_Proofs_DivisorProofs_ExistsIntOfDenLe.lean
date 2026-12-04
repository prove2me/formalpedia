-- Prove2me | Definitions.hex_62.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntOfDenLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntOfDenLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:12:33.647403+00:00
-- url     : https://prove2.me/theorems/62f6ee82-5bc1-545a-9fad-7d05ffa0e698
-- title:
--   Exists Int Of Den Le
-- statement:
--   Definitions and structural lemmas for Exists Int Of Den Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntOfDenLe.lean

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_89.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfBoundedImageInFinitelyGeneratedSubgroupStatement
import Definitions.hex_40.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingsRealIndependent
import Definitions.hex_55.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedVectorSquaredBound
import Definitions.hex_6d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupTestFunctionSupportBoundedDenominatorsStatement
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicDenominatorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
namespace GlobalTheory.FinFix
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.FinFix


