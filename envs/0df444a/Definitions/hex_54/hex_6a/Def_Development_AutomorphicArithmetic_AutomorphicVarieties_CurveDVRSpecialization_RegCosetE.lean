-- Prove2me | Definitions.hex_54.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RegCosetE
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RegCosetE
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:21:28.544663+00:00
-- url     : https://prove2.me/theorems/546a67d7-5842-4779-8578-f5d05db15e62
-- title:
--   Reg Coset E
-- statement:
--   Definitions and structural lemmas for Reg Coset E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/RegCosetE.lean

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_25.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FullEx
import Definitions.hex_81.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SepOfMinors
import Definitions.hex_a7.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExpSums
import Definitions.hex_23.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
namespace UpperTheory.V.Pr
def blkE {κ : Type} [Field κ] (M : Matrix (Fin 2) (Fin 2) κ) (w : κ) : Matrix (Fin 3) (Fin 3) κ :=
  !![M 0 0, M 0 1, 0; M 1 0, M 1 1, 0; 0, 0, w]
end UpperTheory.V.Pr


