-- Prove2me | Definitions.hex_7c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationCombinationEqIdTracelessIrredu
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationCombinationEqIdTracelessIrredu
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T11:15:14.231489+00:00
-- url     : https://prove2.me/theorems/7c528f1d-fa95-53fc-8033-70c0a9904b12
-- title:
--   Exists Augmentation Combination Eq Id Traceless Irredu
-- statement:
--   Definitions and structural lemmas for Exists Augmentation Combination Eq Id Traceless Irredu, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAugmentationCombinationEqIdTracelessIrredu.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_29.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordConjOfCoord
import Definitions.hex_ef.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNatCoeffsDetSumSmulNeZeroStatement
import Definitions.hex_81.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemOfMulClosedOfDetNeZeroStatement
import Definitions.hex_3e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2AdjointNoInvariantOfIrreducibleStatement
import Definitions.hex_f4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceFormNeZeroOfStableLineIrreducibleStatement
import Definitions.hex_f7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AugSpanOneMemOfOrthogonalThreeStatement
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
noncomputable section
namespace GlobalTheory.Sl2Ad
end GlobalTheory.Sl2Ad


