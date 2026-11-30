-- Prove2me | Definitions.hex_66.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:39:22.137699+00:00
-- url     : https://prove2.me/theorems/66b222d2-0938-49e3-95b5-d76418a0aeb9
-- title:
--   Finrank Le One
-- statement:
--   Definitions and structural lemmas for Finrank Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeOne.lean

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColumnCharacterEigenSubmoduleNeBotStatement
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBotStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockTriVecMulEqSinglePredStatement
import Definitions.hex_61.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOneStatement
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCommonFixedLeOneOfCommutingHeckeStatement
import Definitions.hex_fd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BlockDecompositionExistence
open GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh Formalism.L2.DIV Module
section Exist
variable {F : Type} [Field F] {r : ℕ}
end Exist
section Unique
variable {F : Type} [Field F] {r : ℕ}
end Unique
end GlobalTheory.BlockDecompositionExistence


