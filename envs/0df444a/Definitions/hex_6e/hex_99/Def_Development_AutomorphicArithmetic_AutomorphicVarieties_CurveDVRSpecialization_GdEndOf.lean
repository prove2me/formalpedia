-- Prove2me | Definitions.hex_6e.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GdEndOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GdEndOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T13:44:13.731924+00:00
-- url     : https://prove2.me/theorems/6e994a63-cee3-592d-ac35-b3cf1ffc4efd
-- title:
--   Gd End Of
-- statement:
--   Definitions and structural lemmas for Gd End Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/GdEndOf.lean

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_91.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RankTwoAutomorphyDescendsFromAbelianCMToRat
import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_e6.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_LkMarks
import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FinEndOfFinPt
import Definitions.hex_29.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_OrthogonalPairingFromIntertwiner
import Definitions.hex_c2.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_AutEnd2OfAutPt
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IneLeFixingSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V


