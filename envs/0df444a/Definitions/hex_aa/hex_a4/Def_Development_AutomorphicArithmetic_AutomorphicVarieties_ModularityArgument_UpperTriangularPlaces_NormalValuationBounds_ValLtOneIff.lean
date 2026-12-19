-- Prove2me | Definitions.hex_aa.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_NormalValuationBounds_ValLtOneIff
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_NormalValuationBounds_ValLtOneIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T02:18:53.40715+00:00
-- url     : https://prove2.me/theorems/aaa4693f-585d-5508-829c-b8eac2df5514
-- title:
--   Val Lt One Iff
-- statement:
--   Definitions and structural lemmas for Val Lt One Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/UpperTriangularPlaces/NormalValuationBounds/ValLtOneIff.lean

import Definitions.hex_a3.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_PtLawsOf
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp UpperTheory.V.Z.Win
open scoped Pointwise
namespace UpperTheory.V.Keep
section Place
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
end Place
section Mat
end Mat
end UpperTheory.V.Keep
end


