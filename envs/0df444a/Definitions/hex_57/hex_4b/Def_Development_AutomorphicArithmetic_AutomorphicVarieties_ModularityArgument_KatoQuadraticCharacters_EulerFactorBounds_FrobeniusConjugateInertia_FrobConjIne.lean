-- Prove2me | Definitions.hex_57.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_FrobeniusConjugateInertia_FrobConjIne
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_FrobeniusConjugateInertia_FrobConjIne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T18:19:24.515007+00:00
-- url     : https://prove2.me/theorems/574b6d37-e908-5ed2-b124-a11bbfc99495
-- title:
--   Frob Conj Ine
-- statement:
--   Definitions and structural lemmas for Frob Conj Ine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/FrobeniusConjugateInertia/FrobConjIne.lean

import Definitions.hex_9c.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_SPushPsi
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_43.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharacterFrobV
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.KA UpperTheory.Kd.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Nb
open scoped Matrix MatrixGroups Classical Pointwise
namespace UpperTheory.V.Z.Kato.Nb
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
end UpperTheory.V.Z.Kato.Nb


