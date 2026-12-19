-- Prove2me | Definitions.hex_ef.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalDualityCharacterOrthogonalClasses
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalDualityCharacterOrthogonalClasses
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T15:19:15.802915+00:00
-- url     : https://prove2.me/theorems/ef764e74-a84b-5e1a-83b0-0f3e84e0c5cc
-- title:
--   Local Duality Character Orthogonal Classes
-- statement:
--   Definitions and structural lemmas for Local Duality Character Orthogonal Classes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalDualityCharacterOrthogonalClasses.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_f4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLePowIffDvdStatement
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryOfUniformLimitCoboundariesStatement
import Definitions.hex_39.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAnnihilatorDepthOfNotCoboundaryStatement
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitCharacterOfIntegralCyclotomicProductStatement
import Definitions.hex_0a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryOfOrthogonalDualCharacterModPrimePowStatement
import Definitions.hex_4f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulScalarClassEqSmulAddCoboundaryModPrimePStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix


