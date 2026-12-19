-- Prove2me | Definitions.hex_a9.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_SatOfFrob
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_SatOfFrob
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T02:35:19.72958+00:00
-- url     : https://prove2.me/theorems/a9917c64-b4ca-5c1d-9a89-7600bfca2da0
-- title:
--   Sat Of Frob
-- statement:
--   Definitions and structural lemmas for Sat Of Frob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/OrdinaryJacquetModules/SatOfFrob.lean

import Definitions.hex_3b.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_FlagJ
import Definitions.hex_5f.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_FlagOfRel
import Definitions.hex_3a.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_ExpTor
import Definitions.hex_50.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_ConjTor
import Definitions.hex_41.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_ConjUnl
import Definitions.hex_fb.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_LocalUnitCase_UnitaryIdeleSplitPlaceSection
import Definitions.hex_0c.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_Strong
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne
open GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.UnitaryBC GlobalTheory.PRep UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.CaseU
open UpperTheory.V.W (Plc Lp HidaSetting Vl Resid LamObj UniversalOrdinaryDeterminantRing Pair)
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z UpperTheory.V.Z.Ord


