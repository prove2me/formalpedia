-- Prove2me | Definitions.hex_c3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSchurEndomorphism
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSchurEndomorphism
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:48:02.179317+00:00
-- url     : https://prove2.me/theorems/c32c31fc-cb9b-59fd-bfcf-d1c39aa5c1a0
-- title:
--   Dual Weyl Schur Endomorphism
-- statement:
--   Definitions and structural lemmas for Dual Weyl Schur Endomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylSchurEndomorphism.lean

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
namespace GlobalTheory.LeviCut
end GlobalTheory.LeviCut


