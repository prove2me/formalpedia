-- Prove2me | Definitions.hex_74.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RegCoset
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RegCoset
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:21:04.090914+00:00
-- url     : https://prove2.me/theorems/74c864c6-d972-5c25-b183-f4d647677aad
-- title:
--   Reg Coset
-- statement:
--   Definitions and structural lemmas for Reg Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/RegCoset.lean

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_25.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FullEx
import Definitions.hex_81.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SepOfMinors
import Definitions.hex_a7.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExpSums
import Definitions.hex_d8.hex_c1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalizationExistence
import Definitions.hex_f0.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StronglyIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.V.Pr
open Matrix Polynomial
end UpperTheory.V.Pr


