-- Prove2me | Definitions.hex_44.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatSmulMem
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatSmulMem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T21:14:26.884309+00:00
-- url     : https://prove2.me/theorems/44397095-7c0a-5a61-828f-13490025fc9f
-- title:
--   Exists Nat Smul Mem
-- statement:
--   Definitions and structural lemmas for Exists Nat Smul Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNatSmulMem.lean

import Mathlib
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
import Definitions.hex_70.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.Forms Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.PrincLat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.PrincLat


