-- Prove2me | Definitions.hex_5b.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_InertiaPartMaps_ZEqDimE
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_InertiaPartMaps_ZEqDimE
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T17:13:40.719694+00:00
-- url     : https://prove2.me/theorems/5ba0d118-9434-59c5-b2ae-3037060ba4c8
-- title:
--   ZEq Dim E
-- statement:
--   Definitions and structural lemmas for ZEq Dim E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalDescent/GLDenseRanges/InertiaPartMaps/ZEqDimE.lean

import Definitions.hex_64.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_EigBoxE
import Definitions.hex_96.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_AuTeichEx
import Definitions.hex_38.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_AutomorphicTensorInductionOfLocalPlaces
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
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial ValuativeRel IsLocalRing Filter
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.UnitaryBC
open UpperTheory.V.W (Plc Lp HidaSetting Vl Resid LamObj)
open UpperTheory.V.HV (Coef)
open UpperTheory.V.Hi UpperTheory.V.Hi.CaseU
open UpperTheory.V.Z.Mult (Cp At IsDec CompOf Mult)
open UpperTheory.V.Z.J.D
open scoped Matrix TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
namespace UpperTheory.V.Z.Desc.V0
end UpperTheory.V.Z.Desc.V0


