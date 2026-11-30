-- Prove2me | Definitions.hex_5d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivalenceGeneratedTorusRel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivalenceGeneratedTorusRel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:33:57.302993+00:00
-- url     : https://prove2.me/theorems/5d6b8a54-3f39-4838-ae8f-0f1786619f9a
-- title:
--   Equivalence Generated Torus Rel
-- statement:
--   Definitions and structural lemmas for Equivalence Generated Torus Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivalenceGeneratedTorusRel.lean

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.AdLat GlobalTheory.UCls
noncomputable section
namespace GlobalTheory.UCls
open scoped TensorProduct
open IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
end GlobalTheory.UCls
end


