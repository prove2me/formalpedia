-- Prove2me | Definitions.hex_ad.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNormFromBaseChangeBaseChangeProperties
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNormFromBaseChangeBaseChangeProperties
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:07:12.622047+00:00
-- url     : https://prove2.me/theorems/ada1c7db-6d95-42f3-be23-0f71486fe459
-- title:
--   Is Norm From Base Change Base Change Properties
-- statement:
--   Definitions and structural lemmas for Is Norm From Base Change Base Change Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsNormFromBaseChangeBaseChangeProperties.lean

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
namespace GlobalTheory.CNorm
section
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end
end GlobalTheory.CNorm


