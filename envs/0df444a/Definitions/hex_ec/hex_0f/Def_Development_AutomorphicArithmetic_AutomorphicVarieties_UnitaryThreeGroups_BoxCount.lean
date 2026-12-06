-- Prove2me | Definitions.hex_ec.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxCount
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxCount
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:06:03.938355+00:00
-- url     : https://prove2.me/theorems/ec0fd4cb-eee6-5070-853b-40ec86d188ef
-- title:
--   Box Count
-- statement:
--   Definitions and structural lemmas for Box Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxCount.lean

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
import Definitions.hex_de.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsDecompositionFieldFrobeniusData
import Definitions.hex_10.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CohomologyOfFiniteRepresentation
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_LocalEulerCharacteristicOfPrimeNotMem
import Definitions.hex_c8.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GlobalEulerCharacteristicOdd
import Definitions.hex_7d.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GlobalEulerCharRatOfNeTwo
import Definitions.hex_ab.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FrameCount
import Definitions.hex_6a.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Matrix IsLocalRing Module
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3


