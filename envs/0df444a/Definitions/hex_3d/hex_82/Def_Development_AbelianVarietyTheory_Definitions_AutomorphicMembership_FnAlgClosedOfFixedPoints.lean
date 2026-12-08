-- Prove2me | Definitions.hex_3d.hex_82.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FnAlgClosedOfFixedPoints
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FnAlgClosedOfFixedPoints
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T00:54:00.04514+00:00
-- url     : https://prove2.me/theorems/3d825707-18a7-5bb7-a92d-f592094d8baa
-- title:
--   Fn Alg Closed Of Fixed Points
-- statement:
--   Definitions and structural lemmas for Fn Alg Closed Of Fixed Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FnAlgClosedOfFixedPoints.lean

import Mathlib
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_56.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsometryOfConjSplit
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitLatOfOneOne
import Definitions.hex_e4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComplexLinearOfPureTypes
import Definitions.hex_31.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfDefinite
import Definitions.hex_3f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPureTypePeriodOfSignatureSplit
import Definitions.hex_1a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PermutesPeriodSpacesIdOfFixesCmCurveTorsion
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefficientFieldAlgClosedInFunctionFieldsOfPerio
import Definitions.hex_e9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType
open scoped CategoryTheory.Obj
open GlobalTheory.CompRat (Curve wC wE IsSplit FixesCurve CurveOver SplitLat)
namespace GlobalTheory.ShFam.GeomComp
open GlobalTheory.AnyLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
end GlobalTheory.ShFam.GeomComp


