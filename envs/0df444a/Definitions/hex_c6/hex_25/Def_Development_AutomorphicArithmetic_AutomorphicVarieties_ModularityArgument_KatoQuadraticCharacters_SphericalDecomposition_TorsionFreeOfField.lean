-- Prove2me | Definitions.hex_c6.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_TorsionFreeOfField
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_TorsionFreeOfField
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:46:59.708283+00:00
-- url     : https://prove2.me/theorems/c625a2f4-688b-5982-a3f1-e969458642e7
-- title:
--   Torsion Free Of Field
-- statement:
--   Definitions and structural lemmas for Torsion Free Of Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SphericalDecomposition/TorsionFreeOfField.lean

import Definitions.hex_1d.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_SphOfWit
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_13.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PRepNew
import Definitions.hex_c0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpoEqZeroOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp GlobalTheory.HeckeGal
open UpperTheory.V UpperTheory.V.Af
open scoped Matrix
namespace UpperTheory.V.Z.Kato.WeilSphericalRecords.TwistNewform
local instance (priority := high + 1) torsionFreeOfField (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] :
    Module.IsTorsionFree L Ω :=
  DivisionSemiring.to_moduleIsTorsionFree
end UpperTheory.V.Z.Kato.WeilSphericalRecords.TwistNewform


