-- Prove2me | Definitions.hex_d9.hex_06.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_ToralDeRham_NormEqOneOfIsUnitarisable
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_ToralDeRham_NormEqOneOfIsUnitarisable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:10:03.183876+00:00
-- url     : https://prove2.me/theorems/d9065356-d624-5d91-a764-b481de78a8fe
-- title:
--   Norm Eq One Of Is Unitarisable
-- statement:
--   Definitions and structural lemmas for Norm Eq One Of Is Unitarisable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalGaloisCompatibility/ToralDeRham/NormEqOneOfIsUnitarisable.lean

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_7a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupercuspidalSupportTwistNuCharactersStatement
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Holds7SizeAway
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_9c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodToralOfIsSubquotientProdIrr
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfHasSupportSingleton
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_4c.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_Chl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RoadU
namespace GalTw
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.RoadU.Window
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.RoadU.Window
end
section
end
end GalTw


