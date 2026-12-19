-- Prove2me | Definitions.hex_82.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_PlainTorOfPs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_PlainTorOfPs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T09:59:04.558033+00:00
-- url     : https://prove2.me/theorems/82947e4c-92cf-5fb1-990f-ef8f8ef2eff7
-- title:
--   Plain Tor Of Ps
-- statement:
--   Definitions and structural lemmas for Plain Tor Of Ps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/OrdinaryJacquetModules/PlainTorOfPs.lean

import Definitions.hex_67.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_AtLOf
import Definitions.hex_2d.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_UnitaryGaloisFamilies_PlainGd
import Definitions.hex_43.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HodgeTateWeightsOfLocalGlobal
import Definitions.hex_f7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportOfPrincipalSeriesSubquotient
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrable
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
namespace UpperTheory.V.Z.Ord.AtLOrdinary
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end UpperTheory.V.Z.Ord.AtLOrdinary


