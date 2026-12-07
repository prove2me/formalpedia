-- Prove2me | Definitions.hex_46.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_VlenLe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_VlenLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:39:44.413701+00:00
-- url     : https://prove2.me/theorems/46aefcfb-d0a0-5dd4-a431-1d98347daabf
-- title:
--   Vlen Le
-- statement:
--   Definitions and structural lemmas for Vlen Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/VlenLe.lean

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_ad.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ShaInj
import Definitions.hex_f0.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelLower
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_87.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocGood
import Definitions.hex_69.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_QocEquiv
import Definitions.hex_91.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_LenDirected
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


