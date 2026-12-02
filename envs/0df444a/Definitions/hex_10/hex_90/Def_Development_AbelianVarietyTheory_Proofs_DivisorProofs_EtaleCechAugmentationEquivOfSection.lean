-- Prove2me | Definitions.hex_10.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationEquivOfSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationEquivOfSection
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:43:07.537156+00:00
-- url     : https://prove2.me/theorems/10903d6d-4025-51e4-b53e-79206eadba88
-- title:
--   Etale Cech Augmentation Equiv Of Section
-- statement:
--   Definitions and structural lemmas for Etale Cech Augmentation Equiv Of Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCechAugmentationEquivOfSection.lean

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_24.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoChainsCechOfIsLocallySurjectiveStatement
import Definitions.hex_62.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallySurjectiveEtaleSectionBaseChangeStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
namespace GlobalTheory
end GlobalTheory


