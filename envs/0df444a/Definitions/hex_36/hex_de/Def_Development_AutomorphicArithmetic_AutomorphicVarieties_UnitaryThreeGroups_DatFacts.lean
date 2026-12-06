-- Prove2me | Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:45:59.185966+00:00
-- url     : https://prove2.me/theorems/36de176d-d1b9-5059-bf69-c470f4c0c31b
-- title:
--   Dat Facts
-- statement:
--   Definitions and structural lemmas for Dat Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/DatFacts.lean

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_5f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PsiBar
import Definitions.hex_c7.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_GdIffIndex
import Definitions.hex_44.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_EqOfIndexTwo
import Definitions.hex_12.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CongrFacts
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_52.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3


