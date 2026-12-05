-- Prove2me | Definitions.hex_b4.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedOpenCompactEqFiniteLevelSu
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedOpenCompactEqFiniteLevelSu
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T23:06:33.074936+00:00
-- url     : https://prove2.me/theorems/b4b2d086-bc78-52d5-a368-c4be5733ceb6
-- title:
--   Haar Integral Normalized Open Compact Eq Finite Level Su
-- statement:
--   Definitions and structural lemmas for Haar Integral Normalized Open Compact Eq Finite Level Su, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarIntegralNormalizedOpenCompactEqFiniteLevelSu.lean

import Mathlib
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.BCT.HintLevel
end GlobalTheory.BCT.HintLevel


