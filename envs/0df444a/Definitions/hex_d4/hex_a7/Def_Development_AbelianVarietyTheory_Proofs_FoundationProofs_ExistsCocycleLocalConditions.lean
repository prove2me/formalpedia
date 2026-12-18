-- Prove2me | Definitions.hex_d4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCocycleLocalConditions
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCocycleLocalConditions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T12:13:47.608065+00:00
-- url     : https://prove2.me/theorems/d4a7bf88-891f-533f-af97-c862f9232683
-- title:
--   Exists Cocycle Local Conditions
-- statement:
--   Definitions and structural lemmas for Exists Cocycle Local Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCocycleLocalConditions.lean

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_49.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CohomologyKernelModPrimePowerKilledByFixedPowStatement
import Definitions.hex_ba.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryInertiaIndependentStatement
import Definitions.hex_c5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOneStatement
import Definitions.hex_d9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
namespace GlobalTheory.Ord2.Unbounded
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.Ord2.Unbounded
namespace GlobalTheory.Ord2.Unbounded
end GlobalTheory.Ord2.Unbounded
end


