-- Prove2me | Definitions.hex_02.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBaseChangeCechAugmenta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBaseChangeCechAugmenta
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:44:09.006499+00:00
-- url     : https://prove2.me/theorems/02bfbe4e-4ade-5b96-86e2-f2fa877d5e2d
-- title:
--   Etale Cohomology Equivalence Base Change Cech Augmenta
-- statement:
--   Definitions and structural lemmas for Etale Cohomology Equivalence Base Change Cech Augmenta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyEquivalenceBaseChangeCechAugmenta.lean

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_a6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveCechDescentCohomology
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCechNerveAugmentationIso
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
namespace GlobalTheory.EtC
end GlobalTheory.EtC


