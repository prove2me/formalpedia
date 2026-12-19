-- Prove2me | Definitions.hex_04.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogExplicitReciprocity
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogExplicitReciprocity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T18:42:39.038895+00:00
-- url     : https://prove2.me/theorems/0414ac06-0cb2-5f09-8078-6d45a68a2002
-- title:
--   Kummer Cochain Eq Dlog Explicit Reciprocity
-- statement:
--   Definitions and structural lemmas for Kummer Cochain Eq Dlog Explicit Reciprocity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCochainEqDlogExplicitReciprocity.lean

import Mathlib
import Definitions.hex_92.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTLawAt
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_0f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnnihilatorKaehlerDerivationPrimitiveRootStatement
import Definitions.hex_90.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SqPrimeSmulKaehlerDerivationEqSmulRootOfUnityStatement
import Definitions.hex_0c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTransportsKaehlerRelationsOverInvariantsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ
open scoped Matrix
namespace GlobalTheory.RecOne
section Der
variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Module S M]
end Der
end GlobalTheory.RecOne


