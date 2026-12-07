-- Prove2me | Definitions.hex_09.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KatoEulerSystems_MapReducibleThreeDim
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KatoEulerSystems_MapReducibleThreeDim
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:41:47.674557+00:00
-- url     : https://prove2.me/theorems/09ed7bdd-77c8-5bc3-bda4-6c958679ee56
-- title:
--   Map Reducible Three Dim
-- statement:
--   Definitions and structural lemmas for Map Reducible Three Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KatoEulerSystems/MapReducibleThreeDim.lean

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_13.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsPtOf
import Definitions.hex_8b.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_RootOfCharpoly
import Definitions.hex_3f.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_TanCocIsBK
import Definitions.hex_23.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BlochKatoNonpositiveWeight
import Definitions.hex_0c.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_LiftingTheory
import Definitions.hex_98.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KatoEulerSystems_ReducibleThreeDim
import Definitions.hex_04.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CoboundaryLemmaNoColumn
import Definitions.hex_09.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_PtShape
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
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


