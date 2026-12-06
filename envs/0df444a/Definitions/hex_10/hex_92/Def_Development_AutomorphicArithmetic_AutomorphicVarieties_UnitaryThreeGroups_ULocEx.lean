-- Prove2me | Definitions.hex_10.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ULocEx
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ULocEx
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:10:20.295483+00:00
-- url     : https://prove2.me/theorems/1092eff4-c5ac-5e42-a661-88205e915730
-- title:
--   ULoc Ex
-- statement:
--   Definitions and structural lemmas for ULoc Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ULocEx.lean

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_88.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_UnivEx
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_c1.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PhiCond
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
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


