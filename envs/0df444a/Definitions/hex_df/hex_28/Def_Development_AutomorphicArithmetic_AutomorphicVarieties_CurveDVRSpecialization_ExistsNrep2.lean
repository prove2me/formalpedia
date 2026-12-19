-- Prove2me | Definitions.hex_df.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExistsNrep2
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExistsNrep2
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:34:34.025643+00:00
-- url     : https://prove2.me/theorems/df28bb30-0f12-51b0-8ebd-5e103f71d7f5
-- title:
--   Exists Nrep2
-- statement:
--   Definitions and structural lemmas for Exists Nrep2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ExistsNrep2.lean

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_c5.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_HostFrameEx
import Definitions.hex_85.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PropagationTheoremGL2
import Definitions.hex_d1.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExistsNrep3
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V
namespace UpperTheory.V.Pr.LkPt2
open Matrix
section Mat
variable {A : Type} [CommRing A]
def Bl (X : Matrix (Fin 3) (Fin 3) A) : Prop := X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 1 2 = 0 ∧ X 2 1 = 0
end Mat
end UpperTheory.V.Pr.LkPt2


